module

public import RecognitionMesh
public import HasseExceptionBudget

@[expose] public section

/-! Astra 6.2. Finite frequency budgets with the fixed-strip exponent.
The same inequalities serve both the centred and translated intervals. -/
noncomputable section
namespace RecognitionFrequencies
open Real RecognitionMesh
open scoped Classical

theorem power {E : ℝ} (k : ℕ) (ez : 0≤E) (small : (k:ℝ)*E≤Real.log 2) :
    (1+E)^k≤2 ∧ (1+E)^(k-1)≤2 := by
  have b := pow_le_pow_left₀ (by linarith : 0≤1+E)
    (show 1+E≤Real.exp E by linarith only [Real.add_one_le_exp E]) k
  rw [←Real.exp_nat_mul] at b
  have x := b.trans ((Real.exp_le_exp.mpr small).trans_eq (Real.exp_log (by norm_num)))
  exact ⟨x,(pow_le_pow_right₀ (by linarith) (Nat.sub_le k 1)).trans x⟩

theorem lowBudget {L S E : ℝ} (k l : ℕ) (sp : 0<S) (ep : 0≤E) (lp : 0≤L)
    (ll : ((2*l+1:ℕ):ℝ)≤4*L*S^40) (ee : E≤1/S^45)
    (room : 128*L*(k:ℝ)≤S^5) (small : (k:ℝ)*E≤Real.log 2) :
    ((2*l+1:ℕ):ℝ)*((k:ℝ)*E*(1+E)^(k-1))≤1/16 := by
  have term := mul_le_mul (mul_le_mul_of_nonneg_left ee (Nat.cast_nonneg k)) (power k ep small).2
    (pow_nonneg (by linarith : 0≤1+E) _) (mul_nonneg (Nat.cast_nonneg k) (by positivity : 0≤1/S^45))
  apply (mul_le_mul ll term (by positivity) (by positivity)).trans
  rw [show 4*L*S^40*((k:ℝ)*(1/S^45)*2)=(8*L*k)/S^5 by field_simp [sp.ne'] <;> ring]
  apply (div_le_iff₀ (pow_pos sp 5)).mpr
  linarith only [room]

theorem middle {S w f : ℝ} (k : ℕ) {E : ℝ} (sp : 2≤S) (wp : 1≤w)
    (freq : S^40≤f) (price : E≤1/S^45) (ez : 0≤E) :
    (1/(w*f)+E)^k≤(1/S^39)^k := by
  have ss : 1≤S := by linarith
  have sz : 0<S := by linarith
  have fp : 0<f := (pow_pos sz 40).trans_le freq
  have base := one_div_le_one_div_of_le (pow_pos sz 40)
    (freq.trans (le_mul_of_one_le_left fp.le wp))
  have b := price.trans (one_div_le_one_div_of_le (pow_pos sz 40) (pow_le_pow_right₀ ss (by omega)))
  apply pow_le_pow_left₀ (by positivity) _ k
  apply (add_le_add base b).trans
  rw [show 1/S^40+1/S^40=2/S^40 by ring,div_le_div_iff₀ (pow_pos sz 40) (pow_pos sz 39),
    one_mul,show (40:ℕ)=39+1 by decide,pow_succ S 39]
  exact (mul_le_mul_of_nonneg_right sp (pow_nonneg sz.le 39)).trans_eq (mul_comm _ _)

theorem cost {h : ℝ} (M : ℕ+) (m k l u t : ℕ) {E e w L B : ℝ}
    (hp : 0<h) (up : 0<u) (e₀ : 0≤e) (eE : e≤E)
    (weights : h=(m:ℝ)/(M:ℕ)) (kp : (k:ℝ)*E≤Real.log 2)
    (low : ((2*l+1:ℕ):ℝ)*((k:ℝ)*E*(1+E)^(k-1))≤1/16)
    (high : 16≤h^2*(u:ℝ)) :
    (B≤h/16 → ((2*l+1:ℕ):ℝ)*h*((k:ℝ)*E*(1+E)^(k-1))+B+
        (1+e)^k*((M:ℕ)/(2*(m:ℝ)*u))≤h/2) ∧
    ((1/w)^k*((L/(2*Real.pi))^2*(2/(t:ℝ)))≤1/16 →
    ((2*l+1:ℕ):ℝ)*h*((k:ℝ)*E*(1+E)^(k-1))+
        (h*(1/w)^k)*((L/(2*Real.pi))^2*(2/(t:ℝ)))+h/8+
        (1+e)^k*((M:ℕ)/(2*(m:ℝ)*u))≤h/2) := by
  have pu : 0<(u:ℝ) := Nat.cast_pos.mpr up
  have powB := (power k e₀ ((mul_le_mul_of_nonneg_left eE (Nat.cast_nonneg k)).trans kp)).1
  have frac : ((M:ℕ):ℝ)/(2*(m:ℝ)*u)=1/(2*h*u) := by rw [weights];field_simp
  have tail : (1+e)^k*((M:ℕ)/(2*(m:ℝ)*u))≤h/16 := by
    rw [frac]
    apply (mul_le_mul_of_nonneg_right powB (by positivity)).trans
    rw [show 2*(1/(2*h*u))=1/(h*u) by field_simp <;> ring,div_le_div_iff₀ (mul_pos hp pu) (by norm_num)]
    nlinarith only [high]
  have ll := mul_le_mul_of_nonneg_right low hp.le
  constructor
  · intro mid
    nlinarith only [ll,tail,mid,hp]
  · intro shift
    have sh := mul_le_mul_of_nonneg_left shift hp.le
    nlinarith only [ll,sh,tail,hp]

theorem middlePower {V b : ℝ} (k : ℕ) (eq : (k:ℝ)*b=V) :
    (1/(Real.exp (b/100))^39)^k=Real.exp (-39*V/100) := by
  rw [one_div_pow,←pow_mul,←Real.exp_nat_mul,one_div,←Real.exp_neg]
  congr 1;push_cast;rw [←eq];ring

end RecognitionFrequencies
#print axioms RecognitionFrequencies.lowBudget
#print axioms RecognitionFrequencies.middle
#print axioms RecognitionFrequencies.cost
