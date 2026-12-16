module

public import NativeInitializedField

@[expose] public section

/-! Astra 6.2. The printed uniform probe height bounds every homogeneous
norm in the allowed boxes independently of the later retained rows. -/
noncomputable section
namespace NativeProbeHeight

open Finset NativeInitializedField
open scoped BigOperators Classical

private theorem natAbs_sum_le {I : Type*} (s : Finset I) (z : I → ℤ) :
    (∑ i ∈ s, z i).natAbs ≤ ∑ i ∈ s, (z i).natAbs := by
  exact_mod_cast (by simpa only [Int.abs_eq_natAbs, Nat.cast_sum] using
    (Finset.abs_sum_le_sum_abs z s) : ((∑ i ∈ s, z i).natAbs : ℤ) ≤
      ((∑ i ∈ s, (z i).natAbs : ℕ) : ℤ))

def coefficientMass {n : ℕ} (F : FieldIncidences.Form (n+2)) := ∑ i, (F i).natAbs

def printedNormHeight {N n : ℕ} (P : Proposal N n) (V : ℕ) :=
  (1+P.A.natAbs)^(n+2) * (1+coefficientMass P.form) * (1+V)^(n+2)

theorem leading_le {N n : ℕ} (P : Proposal N n) (V : ℕ) : P.A.natAbs ≤ printedNormHeight P V := by
  have below : P.A.natAbs ≤ coefficientMass P.form :=
    Finset.single_le_sum (f:=fun i => (P.form i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last (n+2)))
  have l : 1 ≤ (1+P.A.natAbs)^(n+2) := Nat.one_le_pow _ _ (by omega)
  have r : 1 ≤ (1+V)^(n+2) := Nat.one_le_pow _ _ (by omega)
  unfold printedNormHeight
  exact below.trans ((by omega : coefficientMass P.form ≤ 1+coefficientMass P.form).trans
    (by simpa only [one_mul, mul_one] using Nat.mul_le_mul (Nat.mul_le_mul l le_rfl) r))

theorem norm_le {N n : ℕ} (P : Proposal N n) (V : ℕ) (v : FieldIncidences.Point)
    (a : v.1 ≤ V) (b : v.2 ≤ V) : FieldIncidences.norm P.form v ≤ printedNormHeight P V := by
  unfold FieldIncidences.norm FieldIncidences.evaluation ProjectiveRoots.homogeneous
  apply (natAbs_sum_le _ _).trans
  have one : 1 ≤ (1+P.A.natAbs)^(n+2) := Nat.one_le_pow _ _ (by omega)
  have expand : (∑ i : Fin (n+2+1), (P.form i).natAbs*(1+V)^(n+2)) =
      coefficientMass P.form * (1+V)^(n+2) := (Finset.sum_mul _ _ _).symm
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (expand.trans_le ?_)
  · simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have vInc : V ≤ 1+V := by omega
    have h1 : v.1^i.val ≤ (1+V)^i.val := Nat.pow_le_pow_left (a.trans vInc) i.val
    have h2 : v.2^(n+2-i.val) ≤ (1+V)^(n+2-i.val) := Nat.pow_le_pow_left (b.trans vInc) _
    calc
      _ ≤ (P.form i).natAbs*(1+V)^i.val*(1+V)^(n+2-i.val) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2
      _ = _ := by
        rw [mul_assoc, ← pow_add]
        congr 2
        have := i.isLt
        omega
  · unfold printedNormHeight
    apply Nat.mul_le_mul_right
    have small : coefficientMass P.form ≤ 1+coefficientMass P.form := by omega
    simpa only [one_mul] using Nat.mul_le_mul one small

end NativeProbeHeight
