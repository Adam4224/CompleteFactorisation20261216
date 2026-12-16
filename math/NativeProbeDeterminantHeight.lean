module

public import NativeProbeMetadata
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The literal primitive-polynomial Sylvester integer obeys
its input-bit-length height bound, directly by the Leibniz formula. -/
noncomputable section
namespace NativeProbeDeterminantHeight

open Finset Matrix Polynomial NativeInitializedField NativeProbeParameters NativeSylvester
open scoped BigOperators Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

theorem determinant_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℤ) (B : ℕ) (h : ∀ i j, (S i j).natAbs≤B) :
    S.det.natAbs ≤ (Fintype.card ι).factorial * B^(Fintype.card ι) := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le univ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, B^(Fintype.card ι) := by
      apply Finset.sum_le_sum
      intro s _
      rw [Int.natAbs_mul]
      change ((Equiv.Perm.sign s : ℤ)).natAbs * (∏ i : ι, S (s i) i).natAbs ≤ _
      rw [Int.units_natAbs,one_mul]
      change Int.natAbsHom (∏ i : ι, S (s i) i) ≤ _
      rw [map_prod]
      exact (Finset.prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun i _ => h (s i) i)).trans_eq (by simp)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul,Nat.cast_id]

theorem poly_coeff {N n : ℕ} (P : Proposal N n) (h : ∀ i, (P.form i).natAbs≤N)
    (i : ℕ) : (P.f.coeff i).natAbs≤N := by
  by_cases li : i≤n+2
  · exact (Nat.le_of_eq (congrArg Int.natAbs (NativeSampledPolynomial.coeff_at P.form ⟨i,by omega⟩))).trans (h _)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [P.degree]; omega),Int.natAbs_zero]
    exact Nat.zero_le _

private theorem slope_coeff {N n : ℕ} (P : Proposal N n) (h : ∀ i, (P.form i).natAbs≤N)
    (i : ℕ) : ((derivative P.f).coeff i).natAbs≤(n+2)*N := by
  by_cases lo : i+1≤n+2
  · rw [coeff_derivative,Int.natAbs_mul]
    have c : (((i:ℤ)+1).natAbs)=i+1 := by
      exact Int.natAbs_natCast (i+1)
    rw [c]
    exact Nat.mul_le_mul (poly_coeff P h _) lo |>.trans_eq (Nat.mul_comm _ _)
  · rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by rw [P.degree]; omega),zero_mul,Int.natAbs_zero]
    exact Nat.zero_le _

theorem sylvester_height {N n : ℕ} (P : Proposal N n) (h : ∀ i, (P.form i).natAbs≤N)
    (i j : Index n) : (matrix n P.f i j).natAbs≤(n+2)*N := by
  unfold matrix column
  cases _e : splitIndex n j with
  | inl l =>
    dsimp only [Sum.elim_inl]
    rw [coeff_mul_X_pow']
    split
    · exact (poly_coeff P h _).trans (by
        have h' := Nat.mul_le_mul_right N (show 1≤n+2 by omega)
        simpa only [Nat.one_mul] using h')
    · exact Nat.zero_le _
  | inr l =>
    dsimp only [Sum.elim_inr]
    rw [coeff_mul_X_pow']
    split
    · exact slope_coeff P h _
    · exact Nat.zero_le _

theorem native_D_size {N n : ℕ} (P : Proposal N n) (big : 64≤N.size)
    (degree : n+2≤N.size) (height : ∀ i, (P.form i).natAbs≤N) :
    D P ≤ 2^(N.size^3) := by
  let b := N.size
  let r := (n+1)+(n+2)
  have delta : D P=(matrix n P.f).det.natAbs := by
    unfold D NativeProbeParameters.bad
    rw [bad_resultant _ _ P.degree, mul_one,Int.natAbs_mul,Int.natAbs_pow]
    simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  rw [delta]
  have estimate := determinant_height (matrix n P.f) ((n+2)*N) (sylvester_height P height)
  change (matrix n P.f).det.natAbs ≤ _ at estimate
  simp only [Index,Fintype.card_fin] at estimate
  apply estimate.trans
  change r.factorial*((n+2)*N)^r ≤ 2^(b^3)
  have bB : b≤2^b := by
    induction b with
    | zero => decide
    | succ i ih =>
      rw [pow_succ]
      have p : 0<2^i := by positivity
      omega
  have rB : r≤2^(b+1) := by
    have h : r≤2*b := by dsimp only [r,b]; omega
    rw [pow_succ]
    exact h.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2 bB)
  have cB : (n+2)*N≤2^(2*b) := by
    rw [Nat.mul_comm 2,show b*2=b+b by omega,pow_add]
    exact Nat.mul_le_mul (degree.trans bB) (Nat.lt_size_self N).le
  calc
    _ ≤ (2^(b+1))^r*(2^(2*b))^r :=
      Nat.mul_le_mul ((Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left rB _)) (Nat.pow_le_pow_left cB _)
    _ = 2^((b+1)*r)*2^((2*b)*r) :=
      congrArg₂ (fun a c : ℕ => a*c) (pow_mul 2 (b+1) r).symm (pow_mul 2 (2*b) r).symm
    _ = 2^((b+1)*r+(2*b)*r) := (pow_add 2 _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have r2 : r≤2*b := by dsimp only [r,b]; omega
      have small : 6*b+2≤b^2 := by
        rw [pow_two]
        have h := Nat.mul_le_mul_right b (show 7≤b by omega)
        omega
      calc
        _ ≤ (b+1)*(2*b)+(2*b)*(2*b) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ r2) (Nat.mul_le_mul_left _ r2)
        _ = (6*b+2)*b := by ring
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ small

end NativeProbeDeterminantHeight
