import Lake
open Lake DSL

package «vernam-formal» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «VernamKernel» where
  roots := #[`VernamKernel]

@[default_target]
lean_exe «vernam-conformance-gen» where
  root := `Main
