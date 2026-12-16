module

public import ConcretePrivateReduction

@[expose] public section

/-! Astra 6.2. The gcd scanner sees exactly the norm obstructions
on the visited private slots. Any valid tracked generator gives the
same proper-divisor success flag on the continuing unit branch. -/
noncomputable section
namespace ConcretePrivateComparison
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation ConcretePrivateReduction
open scoped Classical
variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem bad_norm (c : Classes u v) :
    proper (u*v) ((canonical c).norm.gcd (u*v)) ↔ ¬IsUnit ((canonical c).norm:A u v) := by
  refine ⟨?_,norm_divisor c⟩
  intro h unit
  have cop:=(ZMod.isUnit_iff_coprime (canonical c).norm (u*v)).mp unit
  exact (Nat.lt_irrefl 1) (cop.gcd_eq_one ▸ h.1)

theorem scan_visited {ι : Type} [DecidableEq ι] (start : Classes u v)
    (ends : ι→Classes u v) (ids : List ι) (t : RawFibre (canonical start) (canonical ∘ ends)) :
    let norms:= (canonical start).norm::(ids.map (fun i=>(canonical (t i).val).norm)++
      ids.map (fun i=>(canonical (ends i)).norm))
    (firstGcd (u*v) norms).isSome ↔ blocked start ends ids.toFinset t := by
  intro norms
  rw [firstGcd_iff]
  simp only [norms,List.mem_cons,List.mem_append,List.mem_map,blocked,List.mem_toFinset]
  constructor
  · rintro ⟨a,ha,g⟩
    rcases ha with h|⟨i,hi,h⟩|⟨i,hi,h⟩
    · exact Or.inl ((bad_norm start).mp (h ▸ g))
    · exact Or.inr ⟨i,hi,Or.inl ((bad_norm (t i).val).mp (h.symm ▸ g))⟩
    · exact Or.inr ⟨i,hi,Or.inr ((bad_norm (ends i)).mp (h.symm ▸ g))⟩
  · rintro (h|⟨i,hi,h|h⟩)
    · exact ⟨_,Or.inl rfl,(bad_norm start).mpr h⟩
    · exact ⟨_,Or.inr (Or.inl ⟨i,hi,rfl⟩),(bad_norm (t i).val).mpr h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨i,hi,rfl⟩),(bad_norm (ends i)).mpr h⟩

theorem same_decision {N : ℕ} [NeZero N] {x y z : ZMod N} (two : IsUnit (2:ZMod N))
    (unit : IsUnit x) (sq : y^2=x^2) (sign : sameSign z y) :
    separates x z ↔ separates x y := by
  have same : z^2=x^2 := by rcases sign with h|h <;> simpa [h] using sq
  rw [separates_iff_mixed two unit same,separates_iff_mixed two unit sq]
  rcases sign with e|e
  · rw [e]
  · rw [e]
    simp only [sameSign,neg_eq_iff_eq_neg,neg_neg]
    tauto

end ConcretePrivateComparison
set_option linter.hashCommand false in
#print axioms ConcretePrivateComparison.scan_visited
set_option linter.hashCommand false in
#print axioms ConcretePrivateComparison.same_decision
