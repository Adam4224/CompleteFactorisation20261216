module

public import BitTapeFairStop

@[expose] public section

/-! Stopping at an unbounded first halt. The product formula holds
on the event of returning, with no totality assumption. -/
noncomputable section
namespace BitTape.Fair
open MeasureTheory BitZFair
open scoped Function

variable {ι : Type} [Countable ι] {H : ι → Set Stream} {q : ι → ℕ}

theorem history_sum (hd : Pairwise (Disjoint on H))
    (hp : ∀ i, Determined (q i) (H i)) {S : ι → Set Stream} (hs : ∀ i, MeasurableSet (S i)) :
    law (⋃ i, H i ∩ drop (q i) ⁻¹' S i) = ∑' i, law (H i) * law (S i) := by
  have h : Pairwise (Disjoint on fun i => H i ∩ drop (q i) ⁻¹' S i) :=
    fun _ _ e => (hd e).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_iUnion h (fun i => (hp i).measurable.inter (measurable_drop _ (hs i)))]
  exact tsum_congr fun i => (hp i).mass (hs i)

theorem history_mass (hd : Pairwise (Disjoint on H))
    (hp : ∀ i, Determined (q i) (H i)) {S : Set Stream} (hs : MeasurableSet S) :
    law (⋃ i, H i ∩ drop (q i) ⁻¹' S) = law (⋃ i, H i) * law S := by
  rw [history_sum hd hp (S:=fun _ => S) (fun _ => hs),ENNReal.tsum_mul_right,
    measure_iUnion hd (fun i => (hp i).measurable)]

end BitTape.Fair

namespace BitTape.Machine
open MeasureTheory BitZFair
open Fair (drop)
open scoped Function
variable {I Γ Q : Type} (M : Machine I Γ Q) (x : State I Γ Q)
variable (A : ℕ → Set (State I Γ Q))

def returns : Set Stream := ⋃ a : ℕ × ℕ, M.hit x a.1 a.2 (A a.1)
def returnsTail (S : Set Stream) : Set Stream :=
  ⋃ a : ℕ × ℕ, M.hit x a.1 a.2 (A a.1) ∩ drop a.2 ⁻¹' S

theorem hit_disjoint :
    Pairwise (Disjoint on fun a : ℕ × ℕ => M.hit x a.1 a.2 (A a.1)) := by
  intro a b ne
  apply Set.disjoint_left.mpr
  intro w ha hb
  obtain ⟨eq,eq'⟩ := M.hit_unique x ha hb
  exact ne (Prod.ext eq eq')

theorem returns_measurable : MeasurableSet (M.returns x A) :=
  MeasurableSet.iUnion fun a => M.hit_measurable x a.1 a.2 _

theorem returnsTail_measurable {S : Set Stream} (hs : MeasurableSet S) :
    MeasurableSet (M.returnsTail x A S) :=
  MeasurableSet.iUnion fun a =>
    (M.hit_measurable x a.1 a.2 _).inter (Fair.measurable_drop _ hs)

theorem returnsTail_mass {S : Set Stream} (hs : MeasurableSet S) :
    law (M.returnsTail x A S) = law (M.returns x A) * law S :=
  Fair.history_mass (M.hit_disjoint x A) (q:=Prod.snd)
    (fun a => M.hit_determined x a.1 a.2 (A a.1)) hs

theorem returnsTail_real {S : Set Stream} (hs : MeasurableSet S) :
    law.real (M.returnsTail x A S) = law.real (M.returns x A) * law.real S := by
  rw [measureReal_def,M.returnsTail_mass x A hs,ENNReal.toReal_mul]
  rfl

def terminates : Set Stream := {w | ∃ t, M.stop (M.after x t w).control=true}

theorem returns_all : M.returns x (fun _ => Set.univ) = M.terminates x := by
  ext w
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp h
    exact ⟨a.1,ha.1⟩
  · intro h
    change ∃ t, M.stop (M.after x t w).control=true at h
    let t := Nat.find h
    refine Set.mem_iUnion.mpr ⟨(t,(M.after x t w).cursor),Nat.find_spec h,?_,rfl,Set.mem_univ _⟩
    intro u lt
    exact Bool.eq_false_iff.mpr (Nat.find_min h lt)

theorem fair_suffix (full : law (M.terminates x)=1) {S : Set Stream} (hs : MeasurableSet S) :
    law (M.returnsTail x (fun _ => Set.univ) S) = law S := by
  rw [M.returnsTail_mass x _ hs,M.returns_all,full,one_mul]

end BitTape.Machine
#print axioms BitTape.Machine.returnsTail_mass
#print axioms BitTape.Machine.fair_suffix
