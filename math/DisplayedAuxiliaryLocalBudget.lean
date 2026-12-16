module

public import AuxiliaryRationalSquare
public import AuxiliaryEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. Prices for the diagonal, close pairs and separated pairs before rational averaging. -/
noncomputable section
namespace DisplayedAuxiliaryLocalBudget
open Filter Real IntegerInputScales FifthOwnRationalPopulation
open scoped Topology

theorem prices : ∀ᶠ N : ℕ in atTop,
    let a:=(D N)^(600011:ℝ)
    let j:=(mesh N:ℝ)
    let f:=(D N)^(-8*B N+800001)+(D N)^(-8*B N)
    let ρ:=(D N)^(-7*B N)
    a/j≤ρ ∧ f≤ρ ∧ ∀T : ℝ,exp ((1/10^9:ℝ)*H N)≤T → 1+a*T≤2*ρ*T^2 := by
  filter_upwards [OriginalMainWeightedAggregate.offDiagonalWith 600011 800001 1 (by norm_num) (by norm_num) zero_le_one,
    AuxiliaryRationalSquare.relativeDebt,geometry] with N off diag geom
  intro a j f ρ
  have a0 : 0≤a := rpow_nonneg (zero_le_one.trans geom.1) _
  have f0 : 0≤f := add_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have ar0 : 0≤a/j := div_nonneg a0 (Nat.cast_nonneg _)
  have t : 3*((13*(2*(1048577:ℝ)^2+2))*(a/j)+f)≤ρ := by
    change 3*((13*(2*(1048577:ℝ)^2+2))*a/j+1*f)≤ρ at off
    rwa [one_mul,mul_div_assoc] at off
  let A : ℝ:=13*(2*(1048577:ℝ)^2+2)
  have scaled : a/j≤A*(a/j):=le_mul_of_one_le_left ar0 (by norm_num [A])
  have nonneg : 0≤A*(a/j):=ar0.trans scaled
  have u := add_nonneg nonneg f0
  have both : A*(a/j)+f≤ρ := (le_mul_of_one_le_left u (by norm_num : (1:ℝ)≤3)).trans t
  refine ⟨scaled.trans ((le_add_of_nonneg_right f0).trans both),(le_add_of_nonneg_left nonneg).trans both,?_⟩
  intro T room
  have t0 := (exp_pos _).le.trans room
  have u : 0≤a*T := mul_nonneg a0 t0
  have v : 0≤ρ*T^2 := mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (sq_nonneg _)
  have h := diag T room
  change 3+123*a*T+ρ*T^2≤2*ρ*T^2 at h
  linarith only [h,u,v]

theorem normalize {a j f ρ m b L n h R S C : ℝ} (a0 : 0≤a) (ρ0 : 0≤ρ)
    (m0 : 0<m) (b0 : 0<b) (C0 : 0<C) (L1 : 1≤L) (n0 : 0≤n)
    (nodes : n≤L*m) (pairs : h≤L*m^2/j) (lower : m*b≤C*S)
    (d : 1+a*(m*b)≤2*ρ*(m*b)^2) (price : a/j≤ρ) (far : f≤ρ)
    (raw : R≤1+(a*b)*n+(a*b^2)*h+(f*b^2)*n^2) :
    R/S^2≤(3*L+L^2)*C^2*ρ := by
  have L0:=zero_le_one.trans L1
  have T0:=mul_pos m0 b0
  have Sp:=pos_of_mul_pos_right (T0.trans_le lower) C0.le
  have hd : 1+(a*b)*n≤L*(2*ρ*(m*b)^2) := calc
    _ ≤ L+(a*b)*(L*m) := add_le_add L1 (mul_le_mul_of_nonneg_left nodes (mul_nonneg a0 b0.le))
    _ = L*(1+a*(m*b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left d L0
  have hc : (a*b^2)*h≤ρ*(L*(m*b)^2) := calc
    _ ≤ (a*b^2)*(L*m^2/j) := mul_le_mul_of_nonneg_left pairs (mul_nonneg a0 (sq_nonneg _))
    _ = (a/j)*(L*(m*b)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right price (mul_nonneg L0 (sq_nonneg _))
  have hf : (f*b^2)*n^2≤ρ*(L^2*(m*b)^2) := calc
    _ ≤ (ρ*b^2)*(L*m)^2 := mul_le_mul (mul_le_mul_of_nonneg_right far (sq_nonneg _))
      (pow_le_pow_left₀ n0 nodes _) (sq_nonneg _) (mul_nonneg ρ0 (sq_nonneg _))
    _ = _ := by ring
  have C' : 0≤(3*L+L^2)*ρ := mul_nonneg (add_nonneg (mul_nonneg (by norm_num) L0) (sq_nonneg _)) ρ0
  apply (div_le_iff₀ (sq_pos_of_pos Sp)).mpr
  calc
    _ ≤ (3*L+L^2)*ρ*(m*b)^2 := raw.trans ((add_le_add (add_le_add hd hc) hf).trans_eq (by ring))
    _ ≤ (3*L+L^2)*ρ*(C*S)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0.le lower 2) C'
    _ = _ := by ring

end DisplayedAuxiliaryLocalBudget
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryLocalBudget.normalize
