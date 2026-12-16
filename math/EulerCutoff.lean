module

public import EulerDyadic
public import PrimitivePrefix

@[expose] public section

/-! Astra 6.2. Parameter-specific primitive Euler-product estimate from
a single uniform bound for the genuine twisted, log-weighted prime prefix. -/
noncomputable section
namespace EulerCutoff
open Finset CharacterPhases EulerPrimeShells EulerDyadic SmoothPrefixTransfer SmoothEulerSeries
open scoped BigOperators Classical

def delta : ℝ := eta/2
def tau : ℝ := sigma-delta
def multiplier := (2*(2:ℝ)^tau/Real.log 2)/(1-(2:ℝ)^(-delta))
def size (m : ℕ) (t : ℝ) := 2+Real.log ((m:ℝ)*(2+|t|))
def PrimeEstimate (A : ℝ) : Prop := ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ →
  ∀(t : ℝ) (n : ℕ),2≤n → ‖primePrefix χ t n‖≤(A*size m t)*(n:ℝ)^tau

theorem multPositive : 0<multiplier := by
  have δp : 0<delta := by norm_num [delta,eta]
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr δp)
  exact div_pos (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.log_pos (by norm_num))) (sub_pos.mpr h)

theorem primeSum {m : ℕ} (χ : Character m) (t : ℝ) (y : ℕ) {z : ℕ} (z₂ : 2≤z)
    {V : ℝ} (vz : 0≤V) (input : ∀n : ℕ,2≤n → ‖primePrefix χ t n‖≤V*(n:ℝ)^tau) :
    ‖∑p∈(y+1).primesBelow,coefficient χ (line sigma t) p‖≤
    (z:ℝ)^(1-sigma)/(1-sigma)+multiplier*V*(z:ℝ)^(-delta) := by
  have sz : 0≤sigma := by norm_num [sigma,eta]
  have so : sigma<1 := by norm_num [sigma,eta]
  have ep : 0<delta := by norm_num [delta,eta]
  have hf := fun a b a₂ ab ba => blockBound χ sz (show 0≤tau by norm_num [tau,sigma,delta,eta]) vz t input (a := a) (b := b) a₂ ab ba
  have tauDiff : tau-sigma= -delta := by unfold tau;ring
  simp_rw [tauDiff] at hf
  have id : (y+1).primesBelow=(Ioc 1 y).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primesBelow,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨le,pp⟩;exact ⟨⟨pp.one_lt,by omega⟩,pp⟩
    · rintro ⟨⟨_,le⟩,pp⟩;exact ⟨by omega,pp⟩
  rw [id,sum_filter]
  change ‖∑p∈Ioc 1 y,primeSeries χ sigma t p‖≤_
  have z₁ : 1≤z := by omega
  have headz := head χ sz so t z₁
  have tailZ : 0≤multiplier*V*(z:ℝ)^(-delta) := mul_nonneg (mul_nonneg multPositive.le vz) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases yz : y≤z
  · by_cases yp : 1≤y
    · have sum := head χ sz so t yp
      apply (sum.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr yz) (sub_pos.mpr so).le) (sub_pos.mpr so).le)).trans
      exact le_add_of_nonneg_right tailZ
    · have emp : Ioc 1 y=∅ := Ioc_eq_empty (by omega)
      rw [emp,sum_empty,norm_zero]
      exact add_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_pos.mpr so).le) tailZ
  · rw [←sum_Ioc_consecutive _ z₁ (le_of_lt (lt_of_not_ge yz))]
    apply (norm_add_le _ _).trans (add_le_add headz ?_)
    apply (geometricTail _ (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      (Real.log_pos (by norm_num)).le) vz) ep hf z₂ (le_of_lt (lt_of_not_ge yz))).trans_eq
    unfold multiplier;ring

theorem cutPrice {U A : ℝ} (u₂ : 2≤U) (az : 0≤A) :
    let z := ⌈U^2⌉₊
    (z:ℝ)^(1-sigma)/(1-sigma)+multiplier*(A*U)*(z:ℝ)^(-delta)≤
      ((2:ℝ)^(1-sigma)/(1-sigma)+multiplier*A)*U^(1-eta) := by
  intro z
  have up : 0<U := by linarith only [u₂]
  have u1 : 1≤U := by linarith only [u₂]
  have a : U^2≤(z:ℝ) := Nat.le_ceil _
  have b : (z:ℝ)≤2*U^2 := by
    have h := Nat.ceil_lt_add_one (sq_nonneg U)
    change (z:ℝ)<_ at h
    nlinarith only [h,sq_nonneg (U-1),u₂]
  have sp : 0<1-sigma := by norm_num [sigma,eta]
  have ep : 0<delta := by norm_num [delta,eta]
  have hd := Real.rpow_le_rpow (Nat.cast_nonneg z) b sp.le
  rw [Real.mul_rpow (by norm_num) (sq_nonneg U),←Real.rpow_natCast U 2,←Real.rpow_mul up.le] at hd
  have headU := Real.rpow_le_rpow_of_exponent_le u1 (show (2:ℝ)*(1-sigma)≤1-eta by norm_num [sigma,eta])
  have tailU := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos up) a (neg_nonpos.mpr ep.le)
  rw [←Real.rpow_natCast U 2,←Real.rpow_mul up.le] at tailU
  have e : U*U^((2:ℕ)*(-delta))=U^(1-eta) := by
    conv_lhs => lhs;rw [←Real.rpow_one U]
    rw [←Real.rpow_add up];congr 1;unfold delta;push_cast;ring
  have l := div_le_div_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left headU (Real.rpow_nonneg (by norm_num) _))) sp.le
  have r := mul_le_mul_of_nonneg_left tailU (mul_nonneg multPositive.le (mul_nonneg az up.le))
  calc
    _ ≤ _ := add_le_add l r
    _ = _ := by rw [show multiplier*(A*U)*U^((2:ℕ)*(-delta))=multiplier*A*(U*U^((2:ℕ)*(-delta))) by ring,e];ring

theorem sublinear {H α ε : ℝ} (hz : 0≤H) (ep : 0<ε) (az : 0<α) (ao : α≤1) :
    ∃K : ℝ,∀U : ℝ,1≤U → H*U^(1-α)≤K+ε*U := by
  let T := max 1 ((H/ε)^(1/α))
  have tp : 0<T := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  refine ⟨H*T^(1-α),fun U u1 => ?_⟩
  have up := (by norm_num : (0:ℝ)<1).trans_le u1
  rcases le_total U T with h|h
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow up.le h (sub_nonneg.mpr ao)) hz).trans
      (le_add_of_nonneg_right (mul_nonneg ep.le up.le))
  · have large : (H/ε)^(1/α)≤U := (le_max_right _ _).trans h
    have r := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hz ep.le) _) large az.le
    rw [←Real.rpow_mul (div_nonneg hz ep.le),one_div_mul_cancel az.ne',Real.rpow_one] at r
    have v := (div_le_iff₀ ep).mp r
    apply (le_add_of_nonneg_left (mul_nonneg hz (Real.rpow_nonneg tp.le _))).trans' 
    rw [Real.rpow_sub up,Real.rpow_one]
    have rpos := Real.rpow_pos_of_pos up α
    rw [←mul_div_assoc,div_le_iff₀ rpos]
    nlinarith only [mul_le_mul_of_nonneg_right v up.le]

end EulerCutoff
#print axioms EulerCutoff.primeSum
#print axioms EulerCutoff.cutPrice
#print axioms EulerCutoff.sublinear
