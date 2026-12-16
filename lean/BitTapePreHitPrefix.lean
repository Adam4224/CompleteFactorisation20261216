module

public import BitTapePreHit

@[expose] public section

/-! Each witness occupies its own fixed slice of the very first
panel. Shrinking to that panel preserves every witness. -/
namespace BitTape.PreHit
open SmallFactorStreamedTrials
open SmallFactorPreparation (power trialDivisor)
open SmallFactorBranch (Divisor)
open BitDirectJoinedPaidAttempt (pre)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 12000
variable {N k n : ℕ} {w t : List Bool}

variable {α : Type} {p : Input α} {b : α}

theorem Fixed.take (h : Fixed k p) (e : p w=some (b,t)) :
    p (w.take k)=some (b,[]) := by
  obtain ⟨u,len,rfl,read⟩ := h e
  rw [←len,List.take_left]
  simpa only [List.append_nil] using read []

theorem Fixed.more (h : Fixed k p) (e : p w=some (b,[])) (v : List Bool) :
    p (w++v)=some (b,v) := by
  obtain ⟨u,_,rfl,read⟩ := h e
  rw [List.append_nil]
  exact read v

def panel (N : ℕ) := trials N * (8*N.size)
def slice (N i : ℕ) (w : List Bool) := (w.drop (i*(8*N.size))).take (8*N.size)

theorem slice_iff (i : ℕ) {a : GenusTwoCompositeDraw.Bits N} :
    packet N (slice N i w)=some (a,[]) ↔ ∃ v,packet N (w.drop (i*(8*N.size)))=some (a,v) := by
  constructor
  · intro e
    let l := w.drop (i*(8*N.size))
    have h := Fixed.more (tuple_fixed N.size 8) e (l.drop (8*N.size))
    change tuple _ _ (l.take (8*N.size)++l.drop (8*N.size))=_ at h
    rw [List.take_append_drop] at h
    exact ⟨_,h⟩
  · rintro ⟨v,e⟩
    exact Fixed.take (tuple_fixed N.size 8) e

theorem slice_panel {i : ℕ} (hi : i<trials N) :
    slice N i (w.take (panel N))=slice N i w := by
  have bound : i*(8*N.size)+8*N.size ≤ panel N := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  unfold slice
  rw [List.drop_take,List.take_take,min_eq_left (by omega)]

variable {pos : 0<N} {big : 1<N}

theorem hit_iff :
    hit pos big w ↔ ∃ i<trials N, ∃ a,packet N (slice N i w)=some (a,[]) ∧
      (execute N (z N) pos big a).isSome=true := by
  constructor
  · rintro ⟨i,hi,a,u,e,test⟩
    exact ⟨i,hi,a,(slice_iff i).mpr ⟨u,e⟩,test⟩
  · rintro ⟨i,hi,a,e,test⟩
    obtain ⟨u,g⟩ := (slice_iff i).mp e
    exact ⟨i,hi,a,u,g,test⟩

theorem hit_panel : hit pos big (w.take (panel N)) ↔ hit pos big w := by
  rw [hit_iff,hit_iff]
  exact exists_congr fun i=>and_congr_right fun hi=>by rw [slice_panel hi]

theorem pre_panel (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 1<N) {d : Divisor N} (ok : pre rh grh N pos w=some (some d,t)) :
    (power N).isSome=true ∨ (trialDivisor N (z N)).isSome=true ∨ hit pos big (w.take (panel N)) :=
  (pre_success rh grh pos big ok).imp_right (Or.imp_right hit_panel.mpr)

end BitTape.PreHit
#print axioms BitTape.PreHit.pre_panel
#print axioms BitTape.PreHit.hit_iff
