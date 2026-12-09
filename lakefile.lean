import Lake
open Lake DSL

-- UnitCert: dual-version unit dictionary conversion and certificate verification.
-- Self-contained: no external dependencies (the image ships a minimal Lean 4.19
-- without core `Rat`, so `UnitCert.Q` is the verified exact rational kernel).

package unitcert where
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`pp.unicode.fun, true⟩
  ]

lean_lib UnitCert where
  srcDir := "src"
  globs := #[.andSubmodules `UnitCert]

@[default_target]
lean_exe unitcert where
  root := `Main
  srcDir := "src"

@[default_target]
lean_exe «unitcert-test» where
  root := `TestMain
  srcDir := "src"
