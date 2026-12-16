module

public import BitTapeEpoch

@[expose] public section

/-! The physical trial has exactly the success probability of the
charged epoch. This is equality of the events on each common prefix
followed by integration under the fair product measure. -/
noncomputable section
namespace BitTape.Epoch
open MeasureTheory
open BitZFair (readPrefix law)
open FairStoppedSuffix.Reader (uniform)
variable {r l : ℕ} {I : Type} {P : BitXHeap.Program r l}
set_option maxHeartbeats 2000000

theorem law_word (f : ℕ) (E : Set Stream) (test : List Bool → Bool)
    (eq : ∀ w, w ∈ E ↔ test (readPrefix f w)=true) :
    law.real E = uniform f (fun x => if test x then 1 else 0) := by
  have h : Fair.Determined f E := by
    intro w v same hw
    have hcut : BitZFair.cut f w = BitZFair.cut f v := funext fun i => same _ i.isLt
    rw [eq,readPrefix,←hcut]
    exact (eq w).mp hw
  have g : (fun w => if test (readPrefix f w) then (1:ℝ) else 0)=
      E.indicator (fun _ => (1:ℝ)) := by
    funext w
    simp [Set.indicator,eq]
  have m := (BitZFair.mean f (fun x => if test x then 1 else 0)).2
  rw [g,integral_indicator_const _ h.measurable,smul_eq_mul,mul_one] at m
  exact m

theorem erase_flag (P : BitXHeap.Program r l) (N j f : ℕ) (w : List Bool) :
    (invoice P N j f w).result.isSome =
      ((BitXHeap.invocation P N j f).account w).result.isSome := by
  have a := BitXHeap.erase_run P ⟨BitXHeap.start P N j,(BitXHeap.start_valid P N j).1⟩ f w
  change _ = invoice P N j f w at a
  rw [←a]
  simp only [BitXHeap.eraseBill,Option.isSome_map]
  rfl

theorem chance (A : Epoch P I) (N j f : ℕ) :
    law.real (A.event N j f) = 1-(BitXHeap.invocation P N j f).epoch.fail := by
  rw [law_word f _ (fun x => (invoice P N j f x).result.isSome) (A.event_iff N j f)]
  simp only [erase_flag]
  let e := BitXHeap.invocation P N j f
  exact (BitEpochCostExpansion.charge_law e.next f f e.mount e.extra f e.entry le_rfl).2.symm

end BitTape.Epoch
#print axioms BitTape.Epoch.chance
