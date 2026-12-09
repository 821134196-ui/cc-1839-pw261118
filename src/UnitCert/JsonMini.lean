import UnitCert.Q

/-!
# `UnitCert.JsonMini` — tiny JSON parser and renderer

The project is dependency-free and only needs the flat-ish JSON subset used by
the certificate/dictionary formats: objects, arrays, strings (with `\uXXXX`
escapes and surrogate pairs), booleans, null, and numbers (kept as raw text so
rational literals are never touched by floating point).

Parsing is line-oriented at the call site; this module parses one complete JSON
value from a `String`.  Rendering produces compact JSON with correctly escaped
strings.
-/

namespace UnitCert

inductive JVal where
  | null
  | bool (b : Bool)
  | num (raw : String)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))
  deriving Repr

namespace JVal

def asStr : JVal → Option String
  | .str s => some s
  | .num r => some r
  | .bool b => some (if b then "true" else "false")
  | _ => none

def asBool : JVal → Option Bool
  | .bool b => some b
  | _ => none

def asArr : JVal → Option (List JVal)
  | .arr xs => some xs
  | _ => none

def asObj : JVal → Option (List (String × JVal))
  | .obj kvs => some kvs
  | _ => none

def field? (kvs : List (String × JVal)) (k : String) : Option JVal :=
  (kvs.find? fun kv => kv.1 == k).map (·.2)

def get? (j : JVal) (k : String) : Option JVal :=
  match j.asObj with
  | some kvs => field? kvs k
  | none => none

def getStr? (j : JVal) (k : String) : Option String :=
  (j.get? k).bind asStr

def getBool? (j : JVal) (k : String) : Option Bool :=
  (j.get? k).bind asBool

end JVal

namespace JsonMini

/-! ## Parser -/

private def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def readHex4 (cs : List Char) : Option (Nat × List Char) :=
  match cs with
  | c1 :: c2 :: c3 :: c4 :: rest => do
    let h1 ← hexVal c1; let h2 ← hexVal c2; let h3 ← hexVal c3; let h4 ← hexVal c4
    some (((((h1 * 16 + h2) * 16 + h3) * 16 + h4), rest))
  | _ => none

/-- Decode a JSON string body (characters between the quotes), handling standard
escapes and `\uXXXX` including UTF-16 surrogate pairs.  `acc` accumulates the
decoded characters in reverse order. -/
private partial def parseStringAux (acc : List Char) :
    List Char → Except String (String × List Char)
  | [] => .error "unterminated string"
  | '"' :: rest => .ok (String.mk acc.reverse, rest)
  | '\\' :: '"' :: rest => parseStringAux ('"' :: acc) rest
  | '\\' :: '\\' :: rest => parseStringAux ('\\' :: acc) rest
  | '\\' :: '/' :: rest => parseStringAux ('/' :: acc) rest
  | '\\' :: 'b' :: rest => parseStringAux ('\x08' :: acc) rest
  | '\\' :: 'f' :: rest => parseStringAux ('\x0c' :: acc) rest
  | '\\' :: 'n' :: rest => parseStringAux ('\n' :: acc) rest
  | '\\' :: 'r' :: rest => parseStringAux ('\r' :: acc) rest
  | '\\' :: 't' :: rest => parseStringAux ('\t' :: acc) rest
  | '\\' :: 'u' :: cs =>
    match readHex4 cs with
    | some (code, rest1) =>
      if 0xD800 ≤ code && code ≤ 0xDBFF then
        match rest1 with
        | '\\' :: 'u' :: cs2 =>
          match readHex4 cs2 with
          | some (lo, rest2) =>
            if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
              let cp := 0x10000 + ((code - 0xD800) <<< 10) + (lo - 0xDC00)
              parseStringAux (Char.ofNat cp :: acc) rest2
            else .error "invalid UTF-16 low surrogate"
          | none => .error "invalid unicode escape (low)"
        | _ => .error "expected low surrogate escape"
      else if 0xDC00 ≤ code && code ≤ 0xDFFF then
        .error "unexpected UTF-16 low surrogate"
      else
        parseStringAux (Char.ofNat code :: acc) rest1
    | none => .error "invalid unicode escape"
  | c :: rest => parseStringAux (c :: acc) rest

private def parseString (cs : List Char) : Except String (String × List Char) :=
  match cs with
  | '"' :: body => parseStringAux [] body
  | _ => .error "expected string"

private def skipWs (cs : List Char) : List Char := cs.dropWhile isWs

private partial def parseNumber (cs : List Char) : Except String (String × List Char) :=
  let rec takeNum (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | c :: rest =>
      if c.isDigit || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'
      then takeNum (c :: acc) rest
      else (acc.reverse, c :: rest)
  let (tokChars, rest) := takeNum [] cs
  if tokChars.isEmpty then .error "expected number" else .ok (String.mk tokChars, rest)

mutual
  private partial def parseValue (cs0 : List Char) : Except String (JVal × List Char) := do
    let cs := skipWs cs0
    match cs with
    | '{' :: rest => parseObjFields rest
    | '[' :: rest => parseArrItems rest
    | '"' :: _ => do let (s, rest) ← parseString cs; pure (.str s, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => pure (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => pure (.bool false, rest)
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => pure (.null, rest)
    | c :: _ =>
      if c.isDigit || c == '-' then do
        let (tok, rest) ← parseNumber cs
        pure (.num tok, rest)
      else .error s!"unexpected character '{c}'"
    | [] => .error "unexpected end of input"

  /-- Parse the fields of an object whose opening `{` was already consumed. -/
  private partial def parseObjFields (cs0 : List Char) : Except String (JVal × List Char) := do
    let cs := skipWs cs0
    match cs with
    | '}' :: rest => pure (.obj [], rest)
    | _ =>
      let (k, rest1) ← parseString cs
      let rest2 := skipWs rest1
      match rest2 with
      | ':' :: rest3 =>
        let (v, rest4) ← parseValue rest3
        let rest5 := skipWs rest4
        match rest5 with
        | ',' :: rest6 =>
          let next ← parseObjFields rest6
          match next with
          | (.obj kvs, rest7) => pure (.obj ((k, v) :: kvs), rest7)
          | _ => .error "internal error while parsing object"
        | '}' :: rest6 => pure (.obj [(k, v)], rest6)
        | _ => .error "expected ',' or '}' in object"
      | _ => .error "expected ':' in object"

  /-- Parse the elements of an array whose opening `[` was already consumed. -/
  private partial def parseArrItems (cs0 : List Char) : Except String (JVal × List Char) := do
    let cs := skipWs cs0
    match cs with
    | ']' :: rest => pure (.arr [], rest)
    | _ =>
      let (v, rest1) ← parseValue cs
      let rest2 := skipWs rest1
      match rest2 with
      | ',' :: rest3 =>
        let next ← parseArrItems rest3
        match next with
        | (.arr vs, rest4) => pure (.arr (v :: vs), rest4)
        | _ => .error "internal error while parsing array"
      | ']' :: rest3 => pure (.arr [v], rest3)
      | _ => .error "expected ',' or ']' in array"
end

/-- Parse one complete JSON value; trailing non-whitespace is an error. -/
def parse (input : String) : Except String JVal := do
  let (j, rest) ← parseValue input.toList
  if (skipWs rest).isEmpty then pure j
  else .error "trailing characters after JSON value"

/-! ## Rendering -/

def escapeString (s : String) : String :=
  let rec go (out : List Char) : List Char → List Char
    | [] => out.reverse
    | c :: rest =>
      let enc : List Char :=
        match c with
        | '"' => ['\\', '"']
        | '\\' => ['\\', '\\']
        | '\n' => ['\\', 'n']
        | '\r' => ['\\', 'r']
        | '\t' => ['\\', 't']
        | '\x08' => ['\\', 'b']
        | '\x0c' => ['\\', 'f']
        | _ =>
          if c.toNat < 0x20 then
            let h := Nat.toDigits 16 c.toNat
            ['\\', 'u', '0', '0'] ++ (if h.length == 1 then ['0'] ++ h else h)
          else [c]
      go (enc.reverse ++ out) rest
  String.mk (go [] s.toList)

partial def render : JVal → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num r => r
  | .str s => "\"" ++ escapeString s ++ "\""
  | .arr xs => "[" ++ String.intercalate "," (xs.map render) ++ "]"
  | .obj kvs =>
    "{" ++ String.intercalate "," (kvs.map fun (k, v) =>
      "\"" ++ escapeString k ++ "\":" ++ render v) ++ "}"

/-- Render a single-line JSON document (JSONL record). -/
def renderLine (j : JVal) : String := render j

end JsonMini

end UnitCert
