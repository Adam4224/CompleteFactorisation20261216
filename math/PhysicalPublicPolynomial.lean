module

public import MainReturnedNormFactors
public import PublicAnchorGuards

@[expose] public section

/-! Astra 6.2. The physical coefficient form has the same signed value
and good-prime slopes as the polynomial used by public reconstruction. -/
noncomputable section
namespace PhysicalPublicPolynomial
open Finset Polynomial FieldIncidences
open scoped Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def polynomial {d : ℕ} (F : Form d) : ℤ[X] := ∑ i : Fin (d+1),monomial i.val (F i)

theorem coeff {d : ℕ} (F : Form d) (i : Fin (d+1)) : (polynomial F).coeff i.val=F i := by
  simp only [polynomial,finsetSum_coeff,coeff_monomial]
  rw [sum_eq_single i]
  · simp
  · intro j _ neq
    have no : j.val≠i.val := fun h=>neq (Fin.ext h)
    simp [no,Ne.symm no]
  · simp

theorem coeffAbove {d : ℕ} (F : Form d) {j : ℕ} (hi : d<j) : (polynomial F).coeff j=0 := by
  simp only [polynomial,finsetSum_coeff,coeff_monomial]
  apply sum_eq_zero
  intro i _
  have no : i.val≠j := by omega
  simp [no,Ne.symm no]

theorem degree {d : ℕ} (F : Form d) (hd : F (Fin.last d)≠0) : (polynomial F).natDegree=d := by
  apply le_antisymm
  · unfold polynomial
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le (F i)).trans (Nat.lt_succ_iff.mp i.isLt)
  · apply le_natDegree_of_ne_zero
    exact (coeff F (Fin.last d)).symm ▸ hd

theorem scale {d : ℕ} (F : Form d) (hd : F (Fin.last d)≠0) (b : ℤ) :
    (polynomial F).scaleRoots b=polynomial (fun i=>F i*b^(d-i.val)) := by
  ext j
  rw [coeff_scaleRoots,degree F hd]
  by_cases hi : j≤d
  · let i : Fin (d+1) := ⟨j,Nat.lt_succ_of_le hi⟩
    let G : Form d := fun k=>F k*b^(d-k.val)
    change (polynomial F).coeff i.val*b^(d-i.val)=(polynomial G).coeff i.val
    rw [coeff F i,coeff G i]
  · have out : d<j := Nat.lt_of_not_ge hi
    rw [coeffAbove F out,coeffAbove _ out,zero_mul]

theorem evaluated {d : ℕ} (F : Form d) (hd : F (Fin.last d)≠0) (a b : ℕ) :
    ((polynomial F).scaleRoots (b:ℤ)).eval (a:ℤ)=evaluation F (a,b) := by
  rw [scale F hd]
  simp only [polynomial,Polynomial.eval_finsetSum,eval_monomial,evaluation,ProjectiveRoots.homogeneous,Prod.fst,Prod.snd]
  apply sum_congr rfl
  intro i _
  ring

theorem guardedRoot {N d r Q : ℕ} (F : Form d) (hd : F (Fin.last d)≠0)
    (anchor : evaluation F (r,Q)=(N:ℤ)) (qU : IsUnit (Q:ZMod N)) :
    aeval (PublicAnchorGuards.point N r Q) (polynomial F)=0 :=
  PublicAnchorGuards.anchor_root (polynomial F) (r:ℤ) (Q:ℤ) ((evaluated F hd r Q).trans anchor)
    (by exact_mod_cast qU)

/-- At a good prime carrying the numerical norm of a primitive point, the
public slope column can use the usual division by its denominator. -/
theorem denominatorGood {d q : ℕ} (F : Form d) (v : Point) (prime : q.Prime)
    (leading : (F (Fin.last d):ZMod q)≠0) (primitive : v.1.Coprime v.2)
    (occurs : (norm F v).factorization q≠0) : (v.2:ZMod q)≠0 := by
  letI : Fact q.Prime := ⟨prime⟩
  intro hz
  have qd := (ZMod.natCast_eq_zero_iff v.2 q).mp hz
  have az : (v.1:ZMod q)≠0 := by
    intro a0
    have d1 := (ZMod.natCast_eq_zero_iff v.1 q).mp a0
    have eg : v.1.gcd v.2=1 := primitive
    exact prime.ne_one (Nat.dvd_one.mp (eg ▸ Nat.dvd_gcd d1 qd))
  have dvd : q∣norm F v := by
    by_contra nd
    exact occurs (Nat.factorization_eq_zero_of_not_dvd nd)
  rw [FieldIncidences.norm,←Int.natCast_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd] at dvd
  simp only [evaluation,ProjectiveRoots.homogeneous,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at dvd
  change ProjectiveRoots.homogeneous (fun i=>(F i:ZMod q)) (v.1:ZMod q) (v.2:ZMod q)=0 at dvd
  rw [hz,ProjectiveRoots.infinityValue] at dvd
  exact (mul_ne_zero leading (pow_ne_zero _ az)) dvd

end PhysicalPublicPolynomial
#print axioms PhysicalPublicPolynomial.evaluated
#print axioms PhysicalPublicPolynomial.guardedRoot
#print axioms PhysicalPublicPolynomial.denominatorGood
