import Lake

open Lake DSL

require "leanprover-community" / "mathlib" @ git "master"

package optimlib where
  testDriver := "OptimlibTest"
  builtinLint := true
  requiresModuleSystem := true

@[default_target]
lean_lib Optimlib where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib OptimlibTest where
  globs := #[`OptimlibTest.+]
  allowNonModules := true

lean_lib Wanted where
  globs := #[`Wanted.+]
