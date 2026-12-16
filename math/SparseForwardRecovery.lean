module

public import SparseScalarTranscript
public import SparseForwardEuclid

@[expose] public section

/-! Astra 6.2. The stopped Euclidean output on exactly twice the row
count of scalar observations recovers the shortest vector polynomial
when the Hankel test succeeds. A transient factor X is retained. -/
noncomputable section
namespace SparseForwardRecovery
open Finset Polynomial SparseMarkedKrylov SparseHankel SparseScalarTranscript SparseForwardEuclid
open scoped Classical Polynomial Matrix BigOperators

variable {F : Type*} [Field F]
variable {R : Type*} [Fintype R] [DecidableEq R]

def recover (m : ℕ) (s : ℕ→F) : Option F[X] :=
  (search m (reversed m s)).map (fun o=>o.den*Polynomial.C o.den.leadingCoeff⁻¹)

private theorem denominator_dvd (T : Matrix R R F) (v u : R→F) {p : F[X]}
    (hp : Shortest T v p) (m : ℕ) (pos : 0<m) (cap : p.natDegree≤m)
    (o : Row F) (ho : Stopped m (reversed m (sequence T v u)) o) :
    o.den ∣ p := by
  let W : F[X] := X^(2*m)
  let P := reversed m (sequence T v u)
  obtain ⟨a,b,pEq,bSmall⟩ := remainder T v u p hp.kills m pos cap
  have repl : b=p*P-a*W := eq_sub_of_add_eq (by simpa only [P,W,add_comm] using pEq.symm)
  have cross : o.den*b-p*o.rem=(p*o.num-o.den*a)*W := by
    rw [repl,ho.equation]
    change o.den*(p*P-a*W)-p*(o.den*P-o.num*W)=(p*o.num-o.den*a)*W
    ring
  have down : (o.den*b-p*o.rem).natDegree<2*m := by
    have dr := ho.remSmall
    have dd := ho.denSmall
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · exact natDegree_mul_le.trans_lt (by omega)
    · exact natDegree_mul_le.trans_lt (by omega)
  have vanish : p*o.num-o.den*a=0 := by
    by_contra nz
    rw [cross] at down
    change ((p*o.num-o.den*a)*(X:F[X])^(2*m)).natDegree<2*m at down
    rw [natDegree_mul nz (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at down
    omega
  apply ho.numeratorCoprime.dvd_of_dvd_mul_right
  exact ⟨a,sub_eq_zero.mp vanish⟩

private theorem denominator_lower (T : Matrix R R F) (v u : R→F) {p : F[X]}
    (m : ℕ) (cap : p.natDegree≤m)
    (invert : (hankel T v p.natDegree u).det≠0)
    (o : Row F) (ho : Stopped m (reversed m (sequence T v u)) o) :
    p.natDegree≤o.den.natDegree := by
  by_contra insufficient
  have short : o.den.natDegree<p.natDegree := by omega
  let H := hankel T v p.natDegree u
  let x : Fin p.natDegree → F := fun j=>o.den.coeff j
  have hx : H.mulVec x=0 := by
    ext i
    let k := 2*m-1-i.val
    have bound := i.isLt
    have kRange : k<2*m := by dsimp only [k]; omega
    have kLower : m≤k := by dsimp only [k]; omega
    have degree : o.den.natDegree≤k := ho.denSmall.trans kLower
    have zer : (o.den*reversed m (sequence T v u)).coeff k=0 := by
      have term := X_pow_dvd_iff.mp (show (X:F[X])^(2*m)∣o.num*X^(2*m) from dvd_mul_left _ _)
      have rel := congrArg (fun p:F[X]=>p.coeff k) ho.equation
      simp only [coeff_sub,term k kRange,sub_zero] at rel
      exact rel.symm.trans (coeff_eq_zero_of_natDegree_lt (ho.remSmall.trans_le kLower))
    have shift : 2*m-1-k=i.val := by dsimp only [k]; omega
    rw [coefficient m _ _ kRange degree,shift] at zer
    have extend : range (o.den.natDegree+1) ⊆ range p.natDegree :=
      range_mono (Nat.succ_le_iff.mpr short)
    have complete : (∑ j∈range p.natDegree,o.den.coeff j*sequence T v u (i.val+j))=0 := by
      rw [←sum_subset extend (by
        intro j _ outside
        have huge : o.den.natDegree<j := by
          simp only [mem_range,not_lt] at outside
          omega
        rw [coeff_eq_zero_of_natDegree_lt huge,zero_mul])]
      exact zer
    change (∑ j : Fin p.natDegree,sequence T v u (i.val+j.val)*o.den.coeff j.val)=0
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => sequence T v u (i.val+j) * o.den.coeff j)]
    calc
      _ = ∑ j ∈ range p.natDegree, o.den.coeff j * sequence T v u (i.val+j) := by
        apply sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = 0 := complete
  have zero := congrArg H⁻¹.mulVec hx
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr invert),Matrix.one_mulVec,
    Matrix.mulVec_zero] at zero
  have nz : o.den.coeff o.den.natDegree≠0 := leadingCoeff_ne_zero.mpr ho.denNonzero
  exact nz (congrFun zero ⟨o.den.natDegree,short⟩)

theorem exact_recovery (T : Matrix R R F) (v u : R→F) {p : F[X]} (hp : Shortest T v p)
    (m : ℕ) (pos : 0<m) (cap : p.natDegree≤m)
    (invert : (hankel T v p.natDegree u).det≠0) :
    recover m (sequence T v u)=some p := by
  obtain ⟨o,got,stopped⟩ := returns m (reversed m (sequence T v u)) pos
    (degree_reversed m pos (sequence T v u))
  have dvd := denominator_dvd T v u hp m pos cap o stopped
  have lower := denominator_lower T v u m cap invert o stopped
  obtain ⟨c,eq⟩ := dvd
  have cnz : c≠0 := fun z=>hp.monic.ne_zero (by simp [eq,z])
  have deg := congrArg natDegree eq
  rw [natDegree_mul stopped.denNonzero cnz] at deg
  have c0 : c.natDegree=0 := by omega
  have const : c=Polynomial.C (c.coeff 0) := eq_C_of_natDegree_eq_zero c0
  have lead := hp.monic.leadingCoeff
  rw [eq,const,leadingCoeff_mul,leadingCoeff_C] at lead
  have lc : c.coeff 0 = o.den.leadingCoeff⁻¹ := by
    rw [←one_div]
    exact (eq_div_iff (leadingCoeff_ne_zero.mpr stopped.denNonzero)).mpr
      (by simpa only [mul_comm] using lead)
  unfold recover
  rw [got]
  change some (o.den*Polynomial.C o.den.leadingCoeff⁻¹)=some p
  rw [eq,const,lc]

end SparseForwardRecovery
#print axioms SparseForwardRecovery.exact_recovery
