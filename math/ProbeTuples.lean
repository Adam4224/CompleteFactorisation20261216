module

public import ProbeClassTest
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Astra 6.2. Simultaneous detection over all supported classes, for the
actual predicate consumed by the public square reconstruction theorem. -/
noncomputable section
namespace ProbeTuples
open Finset Polynomial NumberField IsDedekindDomain SignedCertificates ProbeClassTest
open scoped Classical BigOperators NumberField
variable {K : Type*} [Field K] [NumberField K]
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def tuples (S : Finset α) (k : ℕ) := Fintype.piFinset (fun _ : Fin k => S)

theorem size (S : Finset α) (k : ℕ) : (tuples S k).card=S.card^k := by simp [tuples]

theorem missing (S : Finset α) (H : Finset ι) (hit : ι→α→Prop) (k : ℕ) :
    ((tuples S k).filter (fun P => ∃c∈H,∀j,¬hit c (P j))).card≤
       ∑c∈H,((S.filter (fun p => ¬hit c p)).card)^k := by
  let bad := fun c => tuples (S.filter (fun p => ¬hit c p)) k
  have sub : ((tuples S k).filter (fun P => ∃c∈H,∀j,¬hit c (P j)))⊆H.biUnion bad := by
    intro v hv
    obtain ⟨vs,c,hc,all⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨c,hc,Fintype.mem_piFinset.mpr (fun j => mem_filter.mpr ⟨Fintype.mem_piFinset.mp vs j,all j⟩)⟩
  apply (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simp only [bad,size,le_refl]

theorem simultaneous {f : ℤ[X]} (b : 𝓞 K) (A : ℤ) (keep : ℕ→Prop)
    (S : Finset (Probe f)) (H : Finset (PublicFieldSquares.SquareClass K)) (k : ℕ)
    (covered : ∀c∈@selmerGroup (𝓞 K) _ _ K _ _ _ (PublicIdealParity.badPlaces K (minpoly ℤ b) A keep) 2,c≠1 → c∈H)
    (density : ∀c∈H,3*((S.filter (fun p => ¬Hits b A p c)).card)≤2*S.card) :
    3^k*((tuples S k).filter (fun P => ¬Usable b f A keep P)).card≤
      H.card*2^k*(tuples S k).card := by
  let hit := fun c (P : Probe f) => Hits b A P c
  have sub : ((tuples S k).filter (fun P => ¬Usable b f A keep P))⊆
      ((tuples S k).filter (fun P => ∃c∈H,∀j,¬hit c (P j))) := by
    intro v hv
    obtain ⟨vs,fail⟩ := mem_filter.mp hv
    apply mem_filter.mpr ⟨vs,?_⟩
    by_contra! h
    apply fail
    exact usable b A f keep v (fun c hc non => h c (covered c hc non))
  have first := (card_le_card sub).trans (missing S H hit k)
  apply (Nat.mul_le_mul_left (3^k) first).trans
  rw [mul_sum,size]
  calc
    _ ≤ ∑ _ ∈ H, (2*S.card)^k := by
      apply sum_le_sum
      intro c hc
      rw [←mul_pow]
      exact Nat.pow_le_pow_left (density c hc) k
    _ = _ := by simp [mul_pow,mul_assoc]

end ProbeTuples
#print axioms ProbeTuples.simultaneous
