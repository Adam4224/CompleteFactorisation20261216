module

public import FairFiniteRetry
public import FairKalaiRelativeAtoms
public import LiteralRootTables

@[expose] public section

/-! Astra 6.2. Exact precision and outer retry budget for bounded
sampling of reduced classes. All losses below are unconditional. -/
noncomputable section
namespace ClassSamplerPrecision
open FairKalaiRelativeAtoms

def eps (r : ℕ) : ℝ := (1/2:ℝ)^r
def lower (K r : ℕ) : ℝ := (1-eps r)^(12+K)*(1-3*eps r)^K
def upper (r : ℕ) : ℝ := ((1-eps r)^6)⁻¹
def count (K r : ℕ) := 896*(r+1)*(K+1)^3

theorem range {r : ℕ} (acc : 2≤r) : 0≤eps r ∧ eps r≤1/4 := by
  have e:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) acc
  exact ⟨pow_nonneg (by norm_num) _,by unfold eps;norm_num at e ⊢;exact e⟩

theorem product_loss (a b u v : ℝ) (hq : b≤1) (A : 1-u≤a) (B : 1-v≤b) (lo : 0≤b)
    (nn : 0≤u) : 1-(u+v)≤a*b := by
  have first:=mul_le_mul_of_nonneg_right A lo
  have last:=mul_le_mul_of_nonneg_left hq nn
  nlinarith only [first,last,B]

theorem relative {K r : ℕ} (acc : 2≤r) :
    let e:=eps r
    0<lower K r ∧ 1≤upper r ∧ 1-((18:ℝ)+4*K)*e≤lower K r/upper r := by
  obtain ⟨nn,small⟩:=range acc
  let e:=eps r
  have g : 0<1-e := by dsimp [e];linarith only [small]
  have h : 0<1-3*e := by dsimp [e];linarith only [small]
  have gg : 1-e≤1 := sub_le_self _ nn
  have hh : 1-3*e≤1 := sub_le_self _ (mul_nonneg (by norm_num) nn)
  have l : 0<lower K r := mul_pos (pow_pos g _) (pow_pos h _)
  have U : 1≤upper r := by
    change 1≤((1-e)^6)⁻¹
    simpa only [inv_one] using (inv_anti₀ (pow_pos g 6) (pow_le_one₀ (n := 6) g.le gg))
  refine ⟨l,U,?_⟩
  have gl:=bernoulli e (by linarith only [gg,g.le] : e≤1) (18+K)
  have hl:=bernoulli (3*e) (by linarith only [h.le]) K
  have C:=product_loss _ _ _ _ (pow_le_one₀ (n := K) h.le hh) gl hl
    (pow_nonneg h.le _) (mul_nonneg (Nat.cast_nonneg _) nn)
  have eq : lower K r/upper r=(1-e)^(18+K)*(1-3*e)^K := by
    change ((1-e)^(12+K)*(1-3*e)^K)/((1-e)^6)⁻¹=(_ : ℝ)
    rw [div_inv_eq_mul,show 18+K=(12+K)+6 by omega,pow_add];ring
  rw [eq]
  push_cast at C
  convert C using 1;ring

theorem accuracy {K r R : ℕ} (precision : 2*R*(19+4*K)≤2^r) :
    ((R:ℝ)*(19+4*K))*eps r≤1/2 := by
  have two : (0:ℝ)<2^r := pow_pos (by norm_num) _
  have p : 2*(R:ℝ)*(19+4*K)≤(2:ℝ)^r := by exact_mod_cast precision
  rw [eps,one_div,inv_pow,←div_eq_mul_inv,div_le_iff₀ two];norm_num;linarith only [p]

theorem half {K r R : ℕ} (many : 1≤R) (acc : 2≤r) (precision : 2*R*(19+4*K)≤2^r) :
    (1/2:ℝ)≤lower K r := by
  obtain ⟨lp,up,z⟩:=relative (K:=K) acc
  have e:=accuracy precision
  have Rpos : (1:ℝ)≤R := by exact_mod_cast many
  have kn : (0:ℝ)≤19+4*K := by positivity
  have cost : (19+4*(K:ℝ))*eps r≤1/2 :=
    (mul_le_mul_of_nonneg_right ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right Rpos kn)) (range acc).1).trans e
  have small : (18+4*(K:ℝ))*eps r≤(19+4*(K:ℝ))*eps r := mul_le_mul_of_nonneg_right (by linarith) (range acc).1
  have cut : (1/2:ℝ)≤lower K r/upper r := by linarith only [cost,small,z]
  exact cut.trans ((div_le_self lp.le up))

theorem enough {K r : ℕ} (b : ℝ) (rate : 1/(896*((K:ℝ)+1)^3)≤1-b) (nn : 0≤b) :
    b^(count K r)≤eps r := by
  apply FairFiniteRetry.tail _ _ nn
  have q:=mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (count K r))
  have ex : (count K r:ℝ)*(1/(896*((K:ℝ)+1)^3))=(r:ℝ)+1 := by
    unfold count;push_cast
    field_simp [show (K:ℝ)+1≠0 by positivity] <;> ring
  rw [ex] at q;linarith only [q]

end ClassSamplerPrecision
set_option linter.hashCommand false in
#print axioms ClassSamplerPrecision.relative
