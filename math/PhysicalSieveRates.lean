module

public import PhysicalWindowBudget
public import PhysicalSmoothProjection

@[expose] public section

/-! Astra 6.2. Prices for the two sieve orders. The factorial term is
controlled uniformly at its actual growing order before normalization. -/
noncomputable section
namespace PhysicalSieveRates
open Real Filter TiltedPrimeBand TiltedLimits
open scoped Topology

theorem factorial (k : ℕ) (kp : 0<k) {a : ℝ} (az : 0≤a) :
    a^k/(k.factorial:ℝ)≤(Real.exp 1*a/(k:ℝ))^k := by
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have p := Real.pow_div_factorial_le_exp (k:ℝ) kr.le k
  have cost := mul_le_mul_of_nonneg_left p (pow_nonneg (div_nonneg az kr.le) k)
  rw [div_pow,show Real.exp (k:ℝ)=(Real.exp 1)^k by rw [←Real.exp_nat_mul];simp] at cost
  rw [div_pow,mul_pow]
  convert cost using 1
  all_goals field_simp [pow_ne_zero k kr.ne',(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial:ℝ)≠0)]
  all_goals ring

theorem exponential (k : ℕ) (kp : 0<k) {a b : ℝ} (az : 0≤a) (small : Real.exp 1*a≤k*Real.exp (-b)) :
    a^k/(k.factorial:ℝ)≤Real.exp (-(k:ℝ)*b) := by
  apply (factorial k kp az).trans
  have q := pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos _).le az) (Nat.cast_nonneg k))
    ((div_le_iff₀ (Nat.cast_pos.mpr kp : 0<(k:ℝ))).mpr (small.trans_eq (mul_comm _ _))) k
  exact q.trans_eq (by rw [←Real.exp_nat_mul];congr 1;ring)

theorem numeratorOrder (C : ℝ) (cz : 0≤C) :
    ∀ᶠ L : ℝ in atTop,∀(k : ℕ) (G : ℝ),L^2≤(k:ℝ) → 1≤G → Real.log G≤C*Real.log (2*L) →
    (Real.log G)^k/(k.factorial:ℝ)≤Real.exp (-L^2*Real.log L) := by
  have small := logBudget (2*Real.exp 1*C) (by norm_num : (0:ℝ)<1)
  filter_upwards [small,eventually_ge_atTop (2:ℝ)] with L paid two
  rw [Real.rpow_one] at paid
  have lp : 0<L := by linarith only [two]
  have l1 : 1≤L := by linarith only [two]
  have ll := Real.log_nonneg l1
  have le2 := Real.log_le_log (by norm_num : (0:ℝ)<2) two
  intro k G size g1 hi
  have kp := Nat.cast_pos.mp ((sq_pos_of_pos lp).trans_le size)
  rw [Real.log_mul (by norm_num) lp.ne'] at hi
  have logG : Real.exp 1*Real.log G≤L := by
    have first := mul_le_mul_of_nonneg_left hi (Real.exp_pos 1).le
    have s := mul_le_mul_of_nonneg_left le2 (mul_nonneg (Real.exp_pos 1).le cz)
    nlinarith only [first,s,paid]
  apply (exponential k kp (Real.log_nonneg g1) (b:=Real.log L) ?_).trans
  · exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right size ll])
  · rw [Real.exp_neg,Real.exp_log lp,←div_eq_mul_inv];apply logG.trans
    exact (le_div_iff₀ lp).mpr (by nlinarith only [size])

theorem normalized (h z k ν U len : ℕ) (β ε γ A P Q : ℝ) (one : 1≤P) (qz : 0≤Q) (q1 : Q≤1)
    (ez : 0≤ε) (value : ε≤P*Q) :
    let G := SaddleProducts.global h z γ A
    let T := UniformPattern.cap γ A
    1≤G → G≤P → 1≤T → T≤P →
    (Real.log G)^k/(k.factorial:ℝ)≤Q → (Real.log T)^ν/(ν.factorial:ℝ)≤Q →
    (h.size:ℝ)*(z:ℝ)^(-β)≤Q → (1+(z:ℝ))^(ν+1)*((h:ℝ)*U/len)≤Q →
    2*(ShortFormula.error h z k β ε γ A+UniformPattern.error z ν h U len γ A)≤18*P^3*Q := by
  intro G T g1 gp t1 tp a b tail edge
  have pz := zero_le_one.trans one
  have gz := zero_le_one.trans g1
  have tz := zero_le_one.trans t1
  have p2 := one_le_pow₀ (n := 2) one
  have e1 := mul_le_mul value gp gz (mul_nonneg pz qz)
  have ev : ε≤P := value.trans (mul_le_of_le_one_right pz q1)
  have e2 := mul_le_mul (add_le_add_right ev 2) tail (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (by linarith only [pz] : 0≤2+P)
  have sum : 2*((Real.log G)^k/(k.factorial:ℝ))+ε*G+(2+ε)*((h.size:ℝ)*(z:ℝ)^(-β))≤
      2*Q+(P*Q)*P+(2+P)*Q := by linarith only [a,e1,e2]
  have l0 := Real.log_nonneg g1
  have s0 : 0≤2*((Real.log G)^k/(k.factorial:ℝ))+ε*G+(2+ε)*((h.size:ℝ)*(z:ℝ)^(-β)) := by positivity
  have source := mul_le_mul gp sum s0 pz
  have den := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2)) edge) tp tz (by positivity)
  have pq := mul_le_mul_of_nonneg_right one qz
  have p3q := mul_le_mul_of_nonneg_right p2 (mul_nonneg pz qz)
  have p2q := mul_le_mul_of_nonneg_right one (mul_nonneg pz qz)
  change 2*(G*(2*(Real.log G)^k/(k.factorial:ℝ)+ε*G+(2+ε)*(h.size:ℝ)*(z:ℝ)^(-β))+
    (2*(Real.log T)^ν/(ν.factorial:ℝ)+(1+(z:ℝ))^(ν+1)*((h:ℝ)*U/len))*T)≤_
  have d1 := mul_le_mul_of_nonneg_left p2q pz
  simp only [div_eq_mul_inv] at source den ⊢
  nlinarith only [source,den,pq,p3q,p2q,d1]

end PhysicalSieveRates
#print axioms PhysicalSieveRates.numeratorOrder
#print axioms PhysicalSieveRates.normalized
