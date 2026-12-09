# UnitCert — 双版本单位字典换算与证书核验（Lean 4，全有理精确）

一个**零第三方依赖**的 Lean 4 可执行工程，交付任务要求的全部能力：

- 两版字典（`v1` 旧 / `v2` 新）认识同一缩写 `chi / cun / zhang`，但换算尺度不同；
  旧证书**只按其自身 `version` 归属的字典**判断，绝不回退到新版；
- 合法换版迁移按精确因子比 rescale，**物理量严格不变**，并有 Lean 定理证明（无 `sorry`）；
- 坏 JSON / 坏单位 / 坏有理量等逐条捕获为错误结果，**后续记录继续核验**；
- 两个反例（**同名异量**、**取整碰撞**）均有内核 `decide` 检查的定理和可执行 witness；
- **100,000 条记录**核验实测峰值 RSS ≈ **12.3 MiB**（`wait4 ru_maxrss` = 12,640 KiB；
  `/usr/bin/time -v` = 12,820 KiB），远低于 **96 MiB** 预算，且测量时**两版字典同时驻留**；
  10 万条核验墙钟约 **2.4 秒**。

所有数量运算使用自实现精确有理核 `UnitCert.Q`（分子 `Int` + 正分母 `Nat`，
交叉相乘判等），**核验与迁移路径中没有任何浮点数**。

---

## 1. 需求对照

| 任务要求 | 本工程的实现 | 运行/机器证据 |
|---|---|---|
| 两版字典同名缩写、尺度不同 | `data/units-v1.json`（`chi=1/3`）、`data/units-v2.json`（`chi=3/10`）；`Dict` + `VersionSet` 两版同驻 | `unitcert selftest` 第 4–5 项；oracle 断言 |
| 旧证书不能被新字典误判 | `VersionSet.ofVersion` 按记录 `version` **精确匹配**，无跨版回退；`verifyLine` 归属管线 | `C-TRAP-ACCEPT`：v1 判 `invalid/exact_mismatch`（canonical `1` vs 期望 `9/10`），审计影子 naive-v2 判 `valid` |
| 旧证书服务换版后继续运行 | `verify` 始终加载 `units-v1.json` + `units-v2.json`；汇总输出 `both_versions_resident:true` | 10 万条压测汇总；`scripts/bench_memory.py` |
| 合法迁移保留物理量（有理、无浮点） | `Convert.convertQ q sFrom sTo = q*sFrom/sTo`；`Proofs.convert_preserves_physical` | `#print axioms` 仅 `[propext, Quot.sound]`；oracle 逐条 `Fraction` 复核 preservation |
| 证明换版前后有理等价、无 sorry | `src/UnitCert/Proofs.lean`（含正尺度与任意非零尺度两个版本） | `lake env lean src/UnitCert/Proofs.lean` 输出三条定理的 axioms；构建 `warningAsError=true` 全绿 |
| 反例 (a) 同名异量 | `Counterexamples.same_name_different_quantity`、`trap_accept_divergence` 等，`by decide` | `unitcert cex` 第一段 |
| 反例 (b) 取整碰撞 | `Counterexamples.trunc_collision`（5/6 rold 截断都得 `2`）、`physical_quantities_distinct`（10≠12） | `unitcert cex` 第二段；`data/rounding/` 数据集 + 迁移碰撞富集 |
| 坏单位/坏记录不截断后续 | 纯函数 `verifyLine/migrateLine` 把每种坏输入变成结构化 `error` 结果；`Batch` 逐行流式循环 | `data/certs-mixed.jsonl`：11 行（含 1 行截断 JSON）→ 3 valid / 1 invalid / 7 errors，第 9、11 条照常 valid；oracle 逐行断言 |
| 输入同时含合法等价迁移与显示值冲突 | `data/migration.json` M1–M6（含 `chi→chi-legacy`、`cun→cun-legacy` 保尺度改名）；**没有** `chi→chi`、`zhang→zhang` 同名直连规则 | `data/certs-migrate.jsonl`：4 条迁移且 canonical 不变；`M-ZHANG-CONFLICT` → `same_name_conflict` |
| 分别检查原证书归属 / 精确比较 / 坏项后继续 | `data/certs-core.jsonl`（13 条）、`data/certs-mixed.jsonl`（11 条）、`data/rounding/` | `scripts/oracle_check.py` 132 项独立断言全过 |
| 10 万条峰值 < 96 MiB（两版都在） | 流式 JSONL + 即时输出 + `IO.Ref` 计数器 + 小型碰撞索引 | `scripts/bench_memory.py`：**12.34 MiB < 96 MiB，PASS** |

---

## 2. 构建与一键验收

工具链：本镜像自带的最小 Lean 4.19.0（`/opt/lean`，`lean`/`lake` 已在 PATH），
**没有 Mathlib、没有核心 `Rat`、没有 `norm_num`，工程也不依赖任何网络包**
（`lake-manifest.json` 无外部依赖）。

```bash
cd /workspace

# 构建两个可执行文件（lakefile 开启 warningAsError，警告即失败）
lake build
#   → .lake/build/bin/unitcert        （CLI：verify / migrate / convert / gen-bench / cex / selftest）
#   → .lake/build/bin/unitcert-test   （33 项进程内验收）

# 一键全流程：构建 → 自检 → 反例 → Python 预言机 → 内存闸门
bash scripts/run_all.sh
```

单独运行各阶段：

```bash
./.lake/build/bin/unitcert-test                 # SELFTEST OK — 33 checks passed
./.lake/build/bin/unitcert selftest             # 同一套检查挂在主 CLI 上
./.lake/build/bin/unitcert cex                  # 打印两个反例的 witness 表
python3 -I scripts/oracle_check.py              # 独立 Fraction 预言机，132 项断言
python3 -I scripts/bench_memory.py              # 生成/复用 10 万条并测 RSS 闸门
```

> Python 脚本只用标准库；按隔离要求以 `python3 -I` 运行。本任务不涉及下载归档。

---

## 3. CLI 用法

所有结果 JSONL 写到 stdout（或 `--out FILE`），**汇总 JSON 行写到 stderr**。
`--dicts DIR` 默认 `data`（相对当前工作目录），也可用
`--v1 FILE --v2 FILE [--migration FILE]` 显式指定。

### 3.1 核验旧/新证书（归属判断）

```bash
# 核心场景：13 条，含陷阱证书、容差、负有理量、v2 归属、zhang 冲突
./.lake/build/bin/unitcert verify --dicts data --certs data/certs-core.jsonl

# 坏记录连续性：11 行含截断 JSON / 未知版本 / 未知单位 / 坏有理 / 量纲不符 / 缺字段 / 坏 expected
./.lake/build/bin/unitcert verify --dicts data --certs data/certs-mixed.jsonl

# 结果写文件；--strict 在存在 invalid/error 时退出码 1（批处理本身始终跑完）
./.lake/build/bin/unitcert verify --certs data/certs-core.jsonl --out /tmp/verified.jsonl --strict

# 标准输入（`-`）
echo '{"id":"X","version":"v1","unit":"chi","value":"3","expected":"1"}' \
  | ./.lake/build/bin/unitcert verify --certs -
```

每条输出记录的关键字段：

```json
{
  "line": 3, "id": "C-TRAP-ACCEPT",
  "status": "invalid",                 // valid | invalid | converted | error
  "code": "exact_mismatch",           // 见下表
  "version": "v1", "unit": "chi", "value": "3",
  "factor": "1/3", "dimension": "length",
  "canonical": "1",                   // 按【归属版本】尺度算出的精确物理量（米）
  "expected": "9/10", "tolerance": "0", "difference": "1/10",
  "cross_version": {                   // 仅审计用的跨版影子，绝不影响判定
    "other_version": "v2", "unit": "chi", "same_name": true,
    "scale_equal": false, "conflict": true,
    "naive_canonical": "9/10", "naive_verdict": "valid"
  },
  "message": "canonical 1 != expected 9/10 (exact rational)"
}
```

`code` 取值：

- 成功/判定：`exact_match`、`within_tolerance`、`exact_mismatch`、`tolerance_exceeded`、`converted`（无 `expected` 时只算规范量）；
- 逐条错误（不截断批次）：`missing_version`、`unknown_version`、`missing_unit`、
  `unknown_unit`、`missing_value`、`bad_rational`、`dimension_mismatch`、
  `bad_expected`、`bad_tolerance`、`bad_json`。

stderr 汇总：

```json
{"mode":"verify","lines":13,"valid":11,"invalid":2,"errors":0,
 "code_counts":{"exact_match":10,"within_tolerance":1,"exact_mismatch":1,"tolerance_exceeded":1},
 "dictionaries_loaded":["v1","v2"],"both_versions_resident":true,
 "processing":"streaming-jsonl"}
```

### 3.2 合法迁移（授权规则表 + 精确 rescale + 碰撞检测）

```bash
# 精确迁移（默认 --round exact）
./.lake/build/bin/unitcert migrate --dicts data --certs data/certs-migrate.jsonl

# 取整碰撞数据集：trunc 模式下 R-A/R-B 都发出 "2"，第二条被富集 collision_with
./.lake/build/bin/unitcert migrate --dicts data/rounding \
  --certs data/rounding/certs.jsonl --round trunc
# 可选舍入：exact（默认）| trunc（向零）| floor（向下）| nearest（四舍五入，半数远离零）
```

迁移结果额外字段：`source_version/source_unit/source_value`、
`target_version/target_unit`、`value`（发出值，舍入后）、`exact_value`（精确迁移值）、
`rounding`、`canonical`（源物理量）、`rule_id`、`collision_with`、`collision_canonical`。

碰撞检测键为 `target_version|target_unit|emitted value`：同一显示键下若出现
**不同的 canonical 有理量**，后续记录被标记 `collision_with`/`collision_canonical`，
汇总 `rounding_collisions` 加一。精确模式下 `2` 与 `12/5` 键不同，不会误报。

无授权规则的同名配对（如 `v1:zhang → v2:zhang`，尺度 `10/3` vs `3`）返回
`error / same_name_conflict` 而**不是**按显示名直连；其它无规则配对为 `no_migration_rule`。

### 3.3 单值换算

```bash
# 合法等价迁移：3 v1 chi（1/3 m）→ v2 chi-legacy（同为 1/3 m）= 3
unitcert convert --version v1 --unit chi --value 3 \
  --to-version v2 --to-unit chi-legacy
# → {"converted":"3", ..., "same_name_cross_edition":false,
#    "physical_quantity_preserved":true}

# 同名异量的显式换算（数学上仍精确保物理量：3 旧尺 = 10/3 新尺），
# 但 CLI 明确打出 same_name_cross_edition:true 警示陷阱
unitcert convert --version v1 --unit chi --value 3 \
  --to-version v2 --to-unit chi
# → {"converted":"10/3","target_factor":"3/10",
#    "same_name_cross_edition":true,"physical_quantity_preserved":true}

# 不给目标：只报告归属字典下的 canonical 量
unitcert convert --version v1 --unit chi --value 3   # canonical "1"
```

### 3.4 生成 10 万条确定性负载

```bash
unitcert gen-bench --n 100000 --out data/bench/certs-100k.jsonl
# 17 步 (版本, 单位, 基数) 轮换，每条都带与字典因子严格一致的 expected
```

### 退出码

| 码 | 含义 |
|---|---|
| `0` | 命令正常完成（批处理流已跑完；或 selftest/cex/help 成功） |
| `1` | `selftest` 失败；或 `verify/migrate --strict` 发现 invalid/error 记录 |
| `2` | 用法错误、配置/字典加载失败、IO 异常（顶层 catch 打印 `unitcert: ...`） |
| `3` | `convert` 的防御性保持校验失败（当前算术构造下不可达，由定理保证） |

---

## 4. 形式化证明与反例

### 4.1 有理等价定理（`src/UnitCert/Proofs.lean`）

核心定理：

```lean
theorem convert_preserves_physical (q sFrom sTo : Q) (hst : sTo.num ≠ 0) :
    Q.Eq (Q.mul (convertQ q sFrom sTo) sTo) (Q.mul q sFrom)
```

即 `(q·sFrom/sTo)·sTo` 与 `q·sFrom` 按交叉相乘判等。证明只展开 `Q.Eq/Q.mul/Q.inv`
与 `Int` 乘法引理，配合 `omega`、`ac_rfl` 完成；正尺度情形另由
`convert_preserves_physical_pos` 给出（所有出厂字典因子均为正、加载时校验非零）。

可执行判定与证明关系的连接：

```lean
theorem beq_iff_eq (a b : Q) : Q.beq a b = true ↔ Q.Eq a b
theorem exactAccepts_sound (canonical expected : Q) :
    exactAccepts canonical expected = true ↔ Q.Eq canonical expected
```

在本镜像上实际运行 `lake env lean src/UnitCert/Proofs.lean` 的 `#print axioms` 输出：

```
'UnitCert.Proofs.convert_preserves_physical' depends on axioms: [propext, Quot.sound]
'UnitCert.Proofs.convert_preserves_physical_pos' depends on axioms: [propext, Quot.sound]
'UnitCert.Proofs.exactAccepts_sound' depends on axioms: [propext, Quot.sound]
```

没有 `sorryAx`、没有 `sorry`。

### 4.2 两个反例（`src/UnitCert/Counterexamples.lean`，全部内核 `decide`）

运行 `unitcert cex` 的实际输出：

```
== Counterexample 1: same abbreviation `chi`, two scales ==
  v1 dictionary: 1 chi = 1/3 m
  v2 dictionary: 1 chi = 3/10 m
  old cert 3 chi under v1      -> canonical 1 m
  same text under naive v2     -> canonical 9/10 m
  expected 9/10: correct v1 verdict=false (false=invalid); naive v2 verdict=true (true=accept)

== Counterexample 2: rounding collision (truncation) ==
  scales: 1 rold = 2 canonical; 1 rnew = 5 canonical
  A: 5 rold -> exact 2 rnew -> trunc 2; physical 10
  B: 6 rold -> exact 12/5 rnew -> trunc 2; physical 12
  rounded displays equal: true; exact physical equality: false
```

对应定理包括 `same_name_different_quantity : ¬ Q.Eq (3*v1Chi) (3*v2Chi)`、
`trap_accept_divergence`（v1 判 false ∧ naive-v2 判 true）、
`trap_reject_divergence`（诚实旧证 3 chi expected 1：v1 true ∧ naive-v2 false）、
`trunc_collision`（两者截断均为 2）、`physical_quantities_distinct`（10≠12）、
`exact_check_distinguishes`，以及把一般保持定理应用到该 witness 的
`collision_migration_still_preserves`——**即使发生取整碰撞，精确迁移本身仍逐量守恒**。

---

## 5. 独立预言机与内存闸门

### 5.1 `scripts/oracle_check.py`（132 项检查，全过）

不调用 Lean 的任何算术，自己用 `json` + `fractions.Fraction` 解析字典与输入，
独立重算每条记录的 canonical、容差判定、迁移目标值与碰撞，再逐行比对
`unitcert` 的 JSON 输出；覆盖：

- selftest 计数（33）与 cex witness 文本；
- `certs-core` 13 条的全部状态/代码/canonical，重点四个陷阱/归属记录的跨版影子；
- `certs-mixed` 11 行的逐行代码、id 保持与连续性、`--strict` 退出码；
- stdin（`--certs -`）；
- `certs-migrate` 4 条迁移的目标单元/规则/值/守恒等式与 1 条 `same_name_conflict`；
- `data/rounding` trunc/exact 两种模式的碰撞富集与汇总计数；
- `convert` 四种调用（合法改名、同名警示、仅 canonical、负值）与坏配置退出码；
- 现场生成 2,000 条负载并全量复核（2000/2000 `exact_match`，canonical 逐条一致）。

结果：`ORACLE OK — all 132 independent checks passed`。
（该预言机在开发中实际抓出并推动修复了 migrate 汇总 `same_name_conflicts`
计数器未自增的问题。）

### 5.2 `scripts/bench_memory.py`（96 MiB 闸门）

对 `data/bench/certs-100k.jsonl`（100,000 行，约 9.2 MiB）运行
`unitcert verify --dicts data`（两版字典均加载，汇总断言
`dictionaries_loaded == ["v1","v2"]` 且 `both_versions_resident == true`），
用 `os.wait4` 直接读取 Lean 进程的 `rusage.ru_maxrss`：

```
Verify exit code: 0
Peak RSS (wait4 ru_maxrss): 12640 KiB = 12.34 MiB
Output lines: 100000
Summary: {"lines":100000,"valid":100000,"errors":0,
          "code_counts":{"exact_match":100000},
          "dictionaries_loaded":["v1","v2"],"both_versions_resident":true, ...}
RSS GATE PASS: 12.34 MiB < 96 MiB (headroom 83.66 MiB)
BENCH PASS
```

独立交叉测量 `/usr/bin/time -v`：`Maximum resident set size (kbytes): 12820`
（12.52 MiB），墙钟 2.38 s（用户态 1.92 s）。10 万条 `migrate --round trunc`
压力运行同样 100,000 行输出、峰值 12,972 KiB、2.40 s。

设计上的内存理由：逐行 `getLine` → 立即渲染写出，不累积记录；常驻只有
两份小字典（共 16 个单元定义）、`IO.Ref Counts`（代码计数键数量有限）和
migrate 的 `Std.HashMap` 碰撞索引（键为「版本|单元|显示值」，去重后极小）。

---

## 6. 代码结构

```
lakefile.lean                     Lake 配置（warningAsError，两个 exe + 一个 lib）
src/Main.lean                     unitcert 入口 → Cli.dispatch
src/TestMain.lean                 unitcert-test 入口 → Selftest.runSelftest
src/UnitCert/Q.lean               精确有理核：Q、parse/format、比较、舍入、norm
src/UnitCert/JsonMini.lean        无依赖 JSON 解析/渲染（\uXXXX + 代理对）
src/UnitCert/Dict.lean            UnitDef/Dict/VersionSet/MigRule、JSON 加载与交叉校验
src/UnitCert/Convert.lean         canonicalValue / convertQ / RoundMode / compareExact
src/UnitCert/Engine.lean          纯函数 verifyLine/verifyJ、migrateLine/migrateJ、跨版影子
src/UnitCert/Batch.lean           流式迭代、输出 sink、计数汇总、碰撞索引、runVerify/runMigrate/runConvert
src/UnitCert/Proofs.lean          有理等价定理 + beq_iff_eq + #print axioms
src/UnitCert/Counterexamples.lean 两个反例的 decide 定理与 #eval witness
src/UnitCert/Selftest.lean        33 项进程内验收
src/UnitCert/Cli.lean             参数解析、子命令、gen-bench、help/退出码
data/units-v1.json                旧版字典（chi=1/3, cun=1/30, zhang=10/3 …）
data/units-v2.json                新版字典（chi=3/10, cun=3/100, zhang=3；含 *-legacy 保留尺度）
data/migration.json               M1–M6 授权规则（无同名 chi/zhang 直连）
data/certs-core.jsonl             13 条核心场景（陷阱/归属/容差/负值/稳定单元）
data/certs-mixed.jsonl            11 行坏项与连续性场景
data/certs-migrate.jsonl          5 条迁移场景（4 合法 + 1 同名冲突）
data/rounding/                    取整碰撞专用双字典 + 规则 + 2 条证书
scripts/oracle_check.py           独立 Python 预言机（132 断言）
scripts/bench_memory.py           10 万条 RSS 闸门（wait4 实测）
scripts/run_all.sh                一键验收
```

## 7. 数据集如何覆盖题目三个「分别检查」

1. **原证书归属**：`C-TRAP-ACCEPT` / `C-OLD-CHI-OK` 是 v1 记录，按 v1 判；
   `C-V2-CHI` / `C-V2-CHI-LEGACY` / `C-V2-CUN` / `C-V2-ZHANG` 是 v2 记录按 v2 判；
   `C-ZHANG-CONFLICT` 证明 v1 的 `zhang=10/3` 证书在自己版本下仍有效。
2. **精确比较**：所有判定基于交叉相乘的 `Q.Eq`；`C-TOL-OK`（差恰为容差端点
   `1/100`，含端点通过）与 `C-TOL-FAIL`（差 `2/100`）区分容差语义；
   `C-NEG-MM` 覆盖带符号有理量。
3. **坏项后的继续核验**：`certs-mixed.jsonl` 把 7 类坏记录与
   `C-CONTINUE-AFTER-BAD`、`C-CONTINUE-END` 交错，输出行号与输入物理行一一对应。

---

## 8. 备注

- 本工程在该极简工具链上特意避开了缺失的核心 `Rat`/`norm_num`/`Mathlib`，
  有理核与证明均使用 `Int`/`Nat` 基础引理和 `omega`/`ac_rfl`/`decide`。
- `data/bench/`（10 万条生成负载与核验输出）与 `.lake/` 已加入 `.gitignore`，
  可随时用 `unitcert gen-bench` 与 `scripts/bench_memory.py` 重建。
- 未执行 git commit（按约定仅在用户明确要求时提交）。
