module

public import NativeProbeRemainderHeight
public import Mathlib.Data.Nat.Size
public import NativeProbeDeterminantHeight

@[expose] public section

/-! Astra 6.2. The computed monic order discriminant fits the printed
metadata budget on the actual low-degree coefficient tapes. -/
noncomputable section
namespace NativeProbeOrderHeight

open Polynomial NativeProbeParameters NativeProbeOrderDiscriminant
open NativeProbeDeterminantHeight NativeProbeRemainderHeight NativeInitializedField
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 15500

private theorem scaled_height {N n : ℕ} (P : Proposal N n) (deg : n+2≤N.size)
    (height : ∀ i, (P.form i).natAbs≤N) : High P.g (2^(N.size^2)) := by
  let b := N.size
  let d := n+2
  have lb : 0<(2:ℕ)^b := by positivity
  have fsmall (i : ℕ) : (P.f.coeff i).natAbs≤2^b :=
    (poly_coeff P height i).trans (Nat.lt_size_self N).le
  have A : P.f.leadingCoeff.natAbs≤2^b := fsmall _
  intro i
  change ((P.f.integralNormalization).coeff i).natAbs≤2^(b^2)
  by_cases eq : i=P.f.natDegree
  · have nz : P.f≠0 := P.input.nonzero
    rw [eq,integralNormalization_coeff_natDegree nz,Int.natAbs_one]
    exact Nat.pow_pos (by decide)
  rw [integralNormalization_coeff_ne_natDegree eq,Int.natAbs_mul,Int.natAbs_pow,P.degree]
  calc
    _ ≤ 2^b*(2^b)^(d-1-i) := by
      apply Nat.mul_le_mul
      · exact fsmall _
      · exact Nat.pow_le_pow_left A _
    _ = (2^b)^((d-1-i)+1) := by rw [pow_succ,mul_comm]
    _ ≤ (2^b)^d := Nat.pow_le_pow_right lb (by dsimp only [d]; omega)
    _ = 2^(b*d) := (pow_mul 2 b d).symm
    _ ≤ 2^(b^2) := Nat.pow_le_pow_right (by decide) (by
      rw [pow_two]
      exact Nat.mul_le_mul_left b deg)

theorem native_G_size {N n : ℕ} (P : Proposal N n) (big : 64≤N.size)
    (half : 2*(n+2)≤N.size) (height : ∀ i, (P.form i).natAbs≤N) :
    G P ≤ 2^(N.size^4) := by
  let b := N.size
  let d := n+2
  let C := 2^(b^2)
  let B := (d*C)*(1+C)^d
  have hd : d≤b := by dsimp only [d,b]; omega
  have bpos : 0<b := by omega
  have bd : 0<d := by dsimp only [d]; omega
  have dg : P.g.natDegree=d := (NativeAdjoinedField.sameDegree _).trans P.degree
  have Cpos : 0<C := by dsimp only [C]; positivity
  have bh : ∀ i j : Fin P.g.natDegree, (derivativeMatrix P.g i j).natAbs≤B := by
    intro i j
    have e := matrix_height P.input.monic (dg.symm ▸ bd) (scaled_height P hd height) i j
    simpa only [dg,B] using e
  have normEstimate : G P ≤ d.factorial*B^d := by
    rw [G_integer,discriminantInteger,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    simpa only [Fintype.card_fin,dg] using determinant_height (derivativeMatrix P.g) B bh
  apply normEstimate.trans
  have two : b≤2^b := by
    induction b with
    | zero => decide
    | succ i ih =>
      rw [pow_succ]
      have iPos : 0<2^i := by positivity
      omega
  have powerC : (1+C)^d≤(2^(b^2+1))^d := by
    apply Nat.pow_le_pow_left _ d
    rw [pow_succ]
    change 1+C≤C*2
    omega
  have fact : d.factorial≤(2^b)^d :=
    (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left (hd.trans two) _)
  have expB : b+b^2+(b^2+1)*d≤b^3 := by
    have low : b≤b^2 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right bpos (by decide : 1≤2))
    have high : 5*b^2≤b^3 := by
      calc
        _ = b^2*5 := Nat.mul_comm _ _
        _ ≤ b^2*b := Nat.mul_le_mul_left _ (show 5≤b by omega)
        _ = _ := (pow_succ b 2).symm
    have enhance : 2*(b+b^2+(b^2+1)*d)≤2*b^3 := by
      calc
        _ = 2*b+2*b^2+(b^2+1)*(2*d) := by ring
        _ ≤ 2*b+2*b^2+(b^2+1)*b :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ half) _
        _ = b^3+2*b^2+3*b := by ring
        _ ≤ _ := by omega
    omega
  have entry : B≤2^(b^3) := by
    calc
      _ ≤ (2^b*C)*(2^(b^2+1))^d :=
        Nat.mul_le_mul (Nat.mul_le_mul_right C (hd.trans two)) powerC
      _ = (2^b*2^(b^2))*2^((b^2+1)*d) :=
        congrArg (fun z : ℕ => (2^b*C)*z) (pow_mul 2 (b^2+1) d).symm
      _ = 2^(b+b^2+(b^2+1)*d) := by rw [pow_add,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) expB
  have expG : b*d+b^3*d≤b^4 := by
    have h := Nat.mul_le_mul_left (b+b^3) half
    have one : b^2≤b^4 := Nat.pow_le_pow_right bpos (by decide)
    have he : 2*(b*d+b^3*d)≤2*b^4 := by
      calc
        _ = (b+b^3)*(2*d) := by ring
        _ ≤ (b+b^3)*b := h
        _ = b^2+b^4 := by ring
        _ ≤ _ := by omega
    omega
  calc
    _ ≤ (2^b)^d*(2^(b^3))^d := Nat.mul_le_mul fact (Nat.pow_le_pow_left entry _)
    _ = 2^(b*d)*2^(b^3*d) :=
      congrArg₂ (fun a c : ℕ => a*c) (pow_mul 2 b d).symm (pow_mul 2 (b^3) d).symm
    _ = 2^(b*d+b^3*d) := (pow_add 2 _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) expG

end NativeProbeOrderHeight
