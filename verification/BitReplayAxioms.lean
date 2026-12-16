module

public import Lean.MonadEnv
import all Lean.Util.CollectAxioms

open Lean

namespace BitReplayAxioms

/-- Traverse the bodies and types in a replayed kernel environment without using
the precomputed axiom summaries of imported modules. -/
public def collect (checked : Environment) (roots : Array Name) : NameSet :=
  let (_, result) := ((roots.forM (CollectAxioms.collect (fun _ _ => none))).run checked).run {}
  result.axioms

end BitReplayAxioms
