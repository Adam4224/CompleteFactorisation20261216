module

public import NativeProbeMetadata

@[expose] public section

/-! Astra 6.2. One monic long-division step grows the integer coefficient
bound by at most 1+C. The native order-discriminant matrix fits through
the stated number of such steps. -/
noncomputable section
namespace NativeProbeRemainderHeight

open Polynomial Matrix NativeProbeOrderDiscriminant NativeInitializedField
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 14500

abbrev High (f : ℤ[X]) (C : ℕ) := ∀ i : ℕ, (f.coeff i).natAbs≤C

private theorem step_bound {g a : ℤ[X]} {C B : ℕ} (gh : High g C) (ah : High a B) :
    High (a-g*(Polynomial.C a.leadingCoeff * X^(a.natDegree-g.natDegree))) (B*(1+C)) := by
  intro i
  have fg : ((g*(Polynomial.C a.leadingCoeff * X^(a.natDegree-g.natDegree))).coeff i).natAbs≤C*B := by
    rw [← mul_assoc,coeff_mul_X_pow']
    split
    · rw [coeff_mul_C,Int.natAbs_mul]
      exact Nat.mul_le_mul (gh _) (ah _)
    · exact Nat.zero_le _
  rw [coeff_sub,sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_neg]
  exact (Nat.add_le_add (ah i) fg).trans_eq (by ring)

theorem from_room {g : ℤ[X]} (monic : g.Monic) (positive : 0<g.natDegree)
    {C : ℕ} (gh : High g C) (e : ℕ) (a : ℤ[X]) (B : ℕ)
    (room : a.natDegree+1≤g.natDegree+e) (ah : High a B) :
    High (a %ₘ g) (B*(1+C)^e) := by
  induction e generalizing a B with
  | zero =>
    have deg : a.degree < g.degree := by
      rw [degree_eq_natDegree monic.ne_zero]
      exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
    rw [(modByMonic_eq_self_iff monic).mpr deg,pow_zero,Nat.mul_one]
    exact ah
  | succ e ih =>
    let a' := a-g*(Polynomial.C a.leadingCoeff * X^(a.natDegree-g.natDegree))
    by_cases guard : g.degree≤a.degree ∧ a≠0
    · have ltdeg : a'.degree<a.degree := div_wf_lemma guard monic
      have room' : a'.natDegree+1≤g.natDegree+e := by
        by_cases az : a'=0
        · rw [az,natDegree_zero]
          omega
        · rw [degree_eq_natDegree az,degree_eq_natDegree guard.2] at ltdeg
          have less := Nat.cast_lt.mp ltdeg
          omega
      have reduction : a %ₘ g = a' %ₘ g := by
        unfold modByMonic
        rw [dif_pos monic,dif_pos monic]
        nth_rw 1 [divModByMonicAux]
        dsimp only
        rw [dif_pos guard]
      rw [reduction]
      have h := ih a' (B*(1+C)) room' (step_bound gh ah)
      have eq : (B*(1+C))*(1+C)^e=B*(1+C)^(e+1) := by
        rw [pow_succ]
        ring
      rwa [eq] at h
    · have reduction : a %ₘ g = a := by
        unfold modByMonic divModByMonicAux
        dsimp
        rw [dif_pos monic,if_neg guard]
      rw [reduction]
      intro i
      exact (ah i).trans (by
        simpa only [Nat.mul_one] using (Nat.mul_le_mul_left B (Nat.pow_pos (by omega : 0<1+C))))

private theorem derivative_bound {g : ℤ[X]} {C : ℕ} (gh : High g C) :
    High (derivative g) (g.natDegree*C) := by
  intro i
  rw [coeff_derivative]
  by_cases lo : i+1≤g.natDegree
  · rw [Int.natAbs_mul]
    change (g.coeff (i+1)).natAbs * (((i+1 : ℕ) : ℤ)).natAbs ≤ _
    rw [Int.natAbs_natCast]
    exact (Nat.mul_le_mul (gh _) lo).trans_eq (Nat.mul_comm _ _)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul,Int.natAbs_zero]
    exact Nat.zero_le _

theorem matrix_height {g : ℤ[X]} {C : ℕ} (monic : g.Monic) (positive : 0<g.natDegree)
    (gh : High g C) (i j : Fin g.natDegree) :
    (derivativeMatrix g i j).natAbs≤(g.natDegree*C)*(1+C)^g.natDegree := by
  let a := derivative g * X^j.val
  have room : a.natDegree+1≤g.natDegree+g.natDegree := by
    have h := natDegree_mul_le (p:=derivative g) (q:=(X:ℤ[X])^j.val)
    rw [natDegree_X_pow] at h
    have p := natDegree_derivative_le g
    have _jh := j.isLt
    dsimp only [a]
    omega
  have ah : High a (g.natDegree*C) := by
    intro t
    dsimp only [a]
    rw [coeff_mul_X_pow']
    split
    · exact derivative_bound gh _
    · exact Nat.zero_le _
  exact from_room monic positive gh g.natDegree a (g.natDegree*C) room ah i.val

end NativeProbeRemainderHeight
