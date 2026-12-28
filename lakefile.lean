import Lake
open Lake DSL

package E344Review where
  version := v!"1.0.0"

require PositiveDensity343 from git
  "https://github.com/peilinliu66-dev/erdos-343-positive-density.git" @ "7175f38aa36af3f65aeb5820e2f6103af5031147"
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

/-- Peilin Liu's pinned dependency predates the Lean module system.
Prepare module headers in the local build directory, preserving every proof body.
The original package is read-only. The statement of record does not import this library. -/
target prepareLiuModules pkg : Unit := do
  let depDir := pkg.dir / ".lake" / "packages" / "PositiveDensity343"
  Job.async do
    let outDir := pkg.buildDir / "ported" / "Liu343"
    IO.FS.createDirAll outDir
    for stem in ["Common", "Block", "EGZ", "Pair", "OrderCut", "Boost",
                 "Seed", "Split", "Extension", "DenseScale", "Main"] do
      let file := stem ++ ".lean"
      let source ← IO.FS.readFile (depDir / file)
      let lines := source.splitOn "\n"
      let imports := lines.takeWhile (·.startsWith "import ")
      let body := String.intercalate "\n" (lines.drop imports.length)
      let headers := imports.map fun line =>
        if line.startsWith "import Mathlib." then "public " ++ line
        else "public import Liu343." ++ (line.drop 7).toString
      let output := "-- Peilin Liu, erdos-343-positive-density, " ++ file ++
        " (module header adapted for Lean 4.35)\nmodule\n\n" ++
        String.intercalate "\n" headers ++ "\n\n@[expose] public section\n" ++ body
      let dest := outDir / file
      let old ← if ← dest.pathExists then IO.FS.readFile dest else pure ""
      unless old == output do
        IO.FS.writeFile dest output

lean_lib Liu343 where
  srcDir := ".lake/build/ported"
  roots := #[`Liu343]
  needs := #[prepareLiuModules]

lean_lib JSP286

@[default_target] lean_lib Question
@[default_target] lean_lib Answer
