import VernamKernel.Conformance

/-!
# vernam-conformance-gen

Executable CLI emitting deterministic canonical JSON conformance vectors from
the machine-checked Lean 4 `VernamKernel` specification.

Usage:
  `lake exe vernam-conformance-gen [--count <N>] [--seed <S>] [--out <PATH>]`
-/

open VernamKernel.Conformance

private structure CliConfig where
  count : Nat := 1000
  seed : Nat := 1447383630159155
  outPath : Option String := none

private def parseArgs : List String → CliConfig → Except String CliConfig
  | [], cfg => .ok cfg
  | "--count" :: v :: rest, cfg =>
    match v.toNat? with
    | some n => parseArgs rest { cfg with count := n }
    | none => .error s!"invalid --count value: {v}"
  | "--seed" :: v :: rest, cfg =>
    match v.toNat? with
    | some s => parseArgs rest { cfg with seed := s }
    | none => .error s!"invalid --seed value: {v}"
  | "--out" :: p :: rest, cfg =>
    parseArgs rest { cfg with outPath := some p }
  | arg :: _, _ => .error s!"unknown argument: {arg}"

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error msg =>
    IO.eprintln s!"vernam-conformance-gen error: {msg}"
    return 1
  | .ok cfg =>
    let payload := generateConformanceJson cfg.count cfg.seed
    match cfg.outPath with
    | none =>
      IO.println payload
      return 0
    | some path =>
      IO.FS.writeFile path (payload ++ "\n")
      return 0
