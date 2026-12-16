module

public import RecognitionTarget
public import RecognitionGroup

@[expose] public section

/-! Astra 6.2. Actual integers in the genus-two order interval, divisible by
two exactly once, together with a bound after any admissible order exceptions. -/
noncomputable section
namespace RecognitionOrders
open Real Filter Finset RecognitionTarget PrimeIntervalCount
open scoped Topology Classical

def orders (p : ℝ) (y : ℕ) : Finset ℕ :=
  (range (⌊p^2+p*Real.sqrt p/2⌋₊+1)).filter (fun n : ℕ =>
    p^2-p*Real.sqrt p/2<(n:ℝ) ∧ (n:ℝ)<p^2+p*Real.sqrt p/2 ∧
    (∃m : ℕ,n=2*m ∧ Odd m) ∧ SmoothIntervals.smooth y n)

theorem ellipse {p r : ℝ} (pp : 0<p) (rp : 0≤r) (small : r≤1/2) (radius : r=1/(8*Real.sqrt p)) :
    p^2-p*Real.sqrt p/2 < p^2*Real.exp (-r) ∧ p^2*Real.exp r<p^2+p*Real.sqrt p/2 := by
  have sp := Real.sqrt_pos.mpr pp
  have sq := Real.sq_sqrt pp.le
  have id : p^2*r=p*Real.sqrt p/8 := by
    rw [radius];field_simp [sp.ne'] <;> nlinarith only [sq,congrArg (fun a : ℝ => p*a) sq]
  have den : 0<1-r := by linarith only [small]
  have ed := (Real.exp_bound_div_one_sub_of_interval rp (by linarith only [small] : r<1))
  have hi : Real.exp r≤1+2*r := by
    apply ed.trans
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_nonneg rp (show 0≤1-2*r by linarith only [small])]
  have ps := mul_pos pp sp
  have e0 := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg r) (sq_nonneg p)
  have e1 := mul_le_mul_of_nonneg_left hi (sq_nonneg p)
  constructor <;> nlinarith only [e0,e1,id,ps]

theorem twice {p r : ℝ} (pp : 0<p) (rp : 0≤r) (small : r≤1/2) (radius : r=1/(8*Real.sqrt p))
    (y : ℕ) (yp : 2≤y) :
    (integers y (p^2/2) r).card≤(orders p y).card := by
  let A := integers y (p^2/2) r
  have oddprime : SmoothIntervals.smooth y 2 := by
    apply Nat.mem_smoothNumbers'.mpr
    intro q qp d
    have sq := (Nat.dvd_prime Nat.prime_two).mp d
    rcases sq with rfl|rfl
    · exact False.elim (Nat.not_prime_one qp)
    · omega
  have bounds := ellipse pp rp small radius
  have inc : A.image (fun n : ℕ => 2*n)⊆orders p y := by
    intro v hv
    obtain ⟨n,nh,rfl⟩ := mem_image.mp hv
    obtain ⟨low,up,odd,sm⟩ := (mem_iff (div_pos (sq_pos_of_pos pp) (by norm_num))).mp nh
    have lo' : p^2-p*Real.sqrt p/2<((2*n:ℕ):ℝ) := by push_cast;linarith only [low,bounds.1]
    have hi' : ((2*n:ℕ):ℝ)<p^2+p*Real.sqrt p/2 := by push_cast;linarith only [up,bounds.2]
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_floor_iff (by positivity)).mpr hi'.le)),lo',hi',⟨n,rfl,odd⟩,?_⟩
    exact Nat.mul_mem_smoothNumbers oddprime sm
  have inj : Set.InjOn (fun n : ℕ => 2*n) A := fun a _ b _ h => by change 2*a=2*b at h;omega
  rw [←card_image_of_injOn inj]
  exact card_le_card inc

theorem allInputs (rh : RiemannHypothesis) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ s : ℝ in atTop,Real.exp (3*s/2-(1+eps)*Y s)≤
      ((orders (Real.exp s) ⌊Real.exp (Y s)⌋₊).card:ℝ) := by
  filter_upwards [RecognitionTarget.allInputs rh ep,RecognitionTarget.freqEventually,
    eventually_ge_atTop (64:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with s bound cube large lg
  let p := Real.exp s
  have pp : 0<p := Real.exp_pos _
  have sp : 0<s := by linarith only [large]
  have sqrtp : Real.sqrt p=Real.exp (s/2) := by rw [Real.sqrt_eq_rpow,←Real.exp_mul];congr 1;ring
  have rad : r s=1/(8*Real.sqrt p) := by dsimp only [r];rw [sqrtp,show -s/2= -(s/2) by ring,Real.exp_neg];ring
  have logp : Real.exp (V s)=p^2/2 := by
    dsimp only [V,p];rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul];norm_num
  have rpos : 0≤r s := by dsimp only [r];positivity
  have small := (scalars large lg cube).2.2.2.2.1
  have y₁ : 1≤Y s := (Real.le_sqrt (by norm_num) (mul_nonneg sp.le (by linarith : 0≤Real.log s))).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left lg sp.le,large])
  have prime : 2≤⌊Real.exp (Y s)⌋₊ := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    (by norm_num; linarith only [Real.add_one_le_exp (Y s),y₁])
  rw [logp] at bound
  exact bound.trans (Nat.cast_le.mpr (twice pp rpos (by linarith only [small]) rad _ prime))

theorem everyPrime (rh : RiemannHypothesis) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ p : ℕ in atTop,Real.exp (3*Real.log p/2-(1+eps)*Y (Real.log p))≤
      ((orders (p:ℝ) ⌊Real.exp (Y (Real.log p))⌋₊).card:ℝ) := by
  have toLog : Tendsto (fun p : ℕ => Real.log (p:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [toLog.eventually (allInputs rh ep),eventually_ge_atTop (1:ℕ)] with p h hp
  simpa only [Real.exp_log (show 0<(p:ℝ) by exact_mod_cast hp)] using h

end RecognitionOrders
#print axioms RecognitionOrders.twice
#print axioms RecognitionOrders.everyPrime
