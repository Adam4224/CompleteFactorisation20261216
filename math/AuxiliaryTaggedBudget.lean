module

public import AuxiliaryFieldAllowance

@[expose] public section

/-! Astra 6.2. The original auxiliary large-sieve residual divided by
all original draws, including the excluded affine slope. -/
noncomputable section
namespace AuxiliaryTaggedBudget
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTaggedPopulation AuxiliaryFieldGeometry
open AuxiliaryTaggedEnergy
open scoped Topology Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

theorem finite (rh : RiemannHypothesis) {M V q p y : ℕ}
    (q0 : 0<q) (m32 : 32≤M) (mPrice : primePrice M≤(M:ℝ)/32)
    (volume : V^2≤M) :
    price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤
      (4224*log (M:ℝ)*(tops M V p*V).size)*AuxiliaryTaggedPopulation.reference q p y M V := by
  let Ql := ((3*M/4:ℕ):ℝ)
  let X := (M:ℝ)
  let T := tops M V p*V
  let A : ℝ := (tagNumerators q y M V p).card
  let B : ℝ := (keptDen V q p).card
  let m := AuxiliaryTaggedPopulation.reference q p y M V
  have X1 : 1<X := by dsimp only [X];exact_mod_cast ((by decide : 1<32).trans_le m32)
  have xp := zero_lt_one.trans X1
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr q0
  have lp := log_pos X1
  have e := envLower rh m32 mPrice
  have ql : X/2≤Ql := by
    have r : (M:ℝ)≤2*((3*M/4:ℕ):ℝ) := by exact_mod_cast (show M≤2*(3*M/4) by omega)
    linarith only [r]
  have room : T≤(M)^2 := by
    dsimp only [T,tops]
    calc
      _ ≤ M*V*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ = M*((V)^2) := by ring
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left (M) volume
  have t : (T:ℝ)≤X^2 := by dsimp only [X]; exact_mod_cast room
  have t0 : 0≤(T:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
  have pad : X^2+4*Real.pi*((T:ℝ)+1)≤33*X^2 := by
    have p := mul_le_mul_of_nonneg_right pi_le_four t0
    have x := one_le_pow₀ (n := 2) X1.le
    nlinarith only [p,x,t]
  have product : A*B=m*((q:ℝ)*X) := by
    change A*B=(A*B/((q:ℝ)*X))*((q:ℝ)*X)
    rw [div_mul_cancel₀ _ (mul_pos qp xp).ne']
  have scalar : 0≤(T.size:ℝ)*(A*B) := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have bound := mul_le_mul_of_nonneg_right pad scalar
  have denLo : (X/2)*(X^2/(64*log X))*(q:ℝ)≤Ql*envSize (M)*(q:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul ql e (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) lp.le))
      ((div_pos xp (by norm_num)).trans_le ql).le) qp.le
  have day : 0<(X/2)*(X^2/(64*log X))*(q:ℝ) :=
    mul_pos (mul_pos (div_pos xp (by norm_num)) (div_pos (sq_pos_of_pos xp) (mul_pos (by norm_num) lp))) qp
  have priceLo : 0≤33*X^2*((T.size:ℝ)*(A*B)) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) scalar
  unfold price
  have rearrange : (T.size:ℝ)*A*B=(T.size:ℝ)*(A*B) := by ring
  change (X^2+4*Real.pi*((T:ℝ)+1))*((T.size:ℝ)*A*B)/(Ql*envSize (M)*q)≤_
  rw [rearrange]
  apply (div_le_div₀ priceLo bound day denLo).trans_eq
  rw [product]
  change 33*X^2*((T.size:ℝ)*(m*((q:ℝ)*X)))/((X/2)*(X^2/(64*log X))*(q:ℝ))=
    (4224*log X*(T.size:ℝ))*m
  field_simp [qp.ne',xp.ne',lp.ne'] <;> ring

end AuxiliaryTaggedBudget
#print axioms AuxiliaryTaggedBudget.finite
