module

public import Solution
public import BitZFairVerified
meta import BitReplayAxioms
meta import Lean
public import Lean.Elab.Print

@[expose] public section

/- Traverse proof bodies and types in the kernel environment. No imported
   module's precomputed axiom summary is used by the second check. -/

#print axioms OneNorm.completeFactorisation
#print axioms PaperTheorem.complete
#print axioms PaperTheorem.eventualBound
#print axioms PaperTheorem.compositeBound
#print axioms PaperTheorem.dirichletAssumptions_iff
#print axioms BitTapeSharpVerified.complete
#print axioms BitZFactoringVerified.complete
#print axioms BitZFairVerified.complete

open Lean Elab Command in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
run_cmd do
  -- Load the private data, including imported theorem bodies.
  let env ← Lean.importModules #[{module := `Solution}, {module := `BitZFairVerified}] {}
    (level := .private)
  let roots := #[`OneNorm.completeFactorisation,
                 `PaperTheorem.complete,
                 `PaperTheorem.eventualBound,
                 `PaperTheorem.compositeBound,
                 `PaperTheorem.dirichletAssumptions_iff,
                 `BitTapeSharpVerified.complete,
                 `BitZFactoringVerified.complete,
                 `BitZFairVerified.complete]
  for name in roots do
    unless (env.find? name).any (fun c => c.isTheorem) do
      throwError "Not a theorem: {name}"
  let axs := BitReplayAxioms.collect env roots
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in axs do
    unless allowed.contains ax do throwError "Unapproved axiom: {ax}"
  for ax in allowed do
    unless axs.contains ax do throwError "Expected dependency absent: {ax}"
  logInfo m!"Audited {roots.size} theorems by proof traversal: {axs.toList}"

  -- Resolve the printed references against that same proof environment.
  let appendix := include_str "../paper/sections/lemma-map.tex"
  let mut names : Array Name := #[]
  for part in (appendix.splitOn "\\decl{").drop 1 do
    let n := ((part.splitOn "}").headD "").toName
    unless env.contains n do
      logError m!"Undeclared reference in Appendix I: {n}"
    if !names.contains n then names := names.push n
  if names.isEmpty then throwError "Empty declaration map"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in BitReplayAxioms.collect env names do
    unless allowed.contains ax do throwError "Unapproved axiom in Appendix I: {ax}"
  logInfo m!"Checked {names.size} distinct declarations in Appendix I"
