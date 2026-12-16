module

public import BitTapeThin
public import BitTapeClock
public import BitTapeEpochChance

@[expose] public section

/-! Interface for an admitted attempt. Its public outputs must be safe
on every stream. No coupling to heap states or to the heap program's
consumption of randomness is required. The admission packet and the
pathwise price use the same exponent. -/
noncomputable section
namespace BitTape
open BitXHeap (Safe)
open BitYCutoff (f)
open BitZPrice (index)
open BitZFair (law)
open MeasureTheory

structure Admission where
  depth : ℕ
  positive : 1 ≤ depth
  block : Draw.Block Bool
  exec : ∀ x : List Cell, ∀ w : List Bool, w.length=depth*x.length →
    block.Exec (Thin.setup x []) (Thin.setup x (Thin.mark (Thin.wins w))) w (4*x.length+2)

structure Engine where
  gate : Admission
  block : Draw.Block Compact.Stack
  scale : ℕ → ℕ → ℕ
  small : BitYFeasible.Small BitYParameters.width (fun s => scale s.N s.k)
  out : ℕ → ℕ → Stream → Option ℕ
  coins : ℕ → ℕ → Stream → List Bool
  exec : ∀ N k, 0<N → ∀ w,
    block.Exec (Compact.source N (index k N) (f k N)) (Compact.output N (out N k w))
      (coins N k w) (scale N k * 2^(gate.depth*(f k N).size))
  reads : ∀ N k, 0<N → ∀ w, Draw.Covers w 0 (coins N k w)
  safe : ∀ N k, 0<N → ∀ w d, out N k w=some d → Safe N d

namespace Engine
variable (P : Engine)

def event (N k : ℕ) : Set Stream := {w | (P.out N k w).isSome=true}
def chance (N k : ℕ) := law.real (P.event N k)

theorem measurable {N : ℕ} (pos : 0<N) (k : ℕ) : MeasurableSet (P.event N k) := by
  let t := P.scale N k * 2^(P.gate.depth*(f k N).size)
  have eq : P.event N k = Status.Program.accepts P.block .flag
      (Compact.source N (index k N) (f k N)) (2*t) := by
    ext w
    rw [Status.Program.accepts_iff _ _ (P.exec N k pos w) (P.reads N k pos w) le_rfl]
    change (P.out N k w).isSome=true ↔
      ([Cell.bit (P.out N k w).isSome] : List Cell).head?=some (.bit true)
    simp
  rw [eq]
  exact Status.measurable_win _ _ _ _

end Engine
end BitTape
#print axioms BitTape.Engine.measurable
