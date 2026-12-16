module

public import RecognitionTarget

@[expose] public section

/-! Astra 6.2. Numerical exceptional primes at the cutoff of the printed fast gate. -/
noncomputable section
namespace NumericalPrimeBands
open Filter Real Finset RecognitionSchedule HasseSmoothCentres
open scoped Classical BigOperators Topology

def alpha : ℝ := 7071/10000
def beta : ℝ := 5000/7071
def slack : ℝ := 1/100000
def scale (v : ℝ) := sqrt (v*log v)
def cutoff (p : ℕ) : ℕ := ⌈exp (alpha*scale (log p))⌉₊
def bad (p : ℕ) : Prop :=
  ((orders (cutoff p) p).card:ℝ) < sqrt p*exp (-((beta+slack)*scale (log p)))

private theorem parameters {v : ℝ} (big : 1≤v) (lg : 4≤log v) (cube : (log v)^3≤v) :
    root v≤alpha*scale v ∧ alpha*scale v≤(root v)^2 ∧
    (v/(alpha*scale v))*log (v/(alpha*scale v))≤beta*scale v := by
  have vp := zero_lt_one.trans_le big
  have ap : 0<alpha := by norm_num [alpha]
  have lp : 0<log v := by linarith only [lg]
  have sp : 0<scale v := sqrt_pos.mpr (mul_pos vp lp)
  have sq : (scale v)^2=v*log v := sq_sqrt (mul_nonneg vp.le lp.le)
  have sy := mul_pos ap sp
  have rv : 0≤root v := rpow_nonneg vp.le _
  have rc := rootCube vp.le
  have r1 : 1≤root v := one_le_rpow big (by norm_num)
  have lv : log v≤root v :=
    (pow_le_pow_iff_left₀ lp.le rv (by decide : 3≠0)).mp (cube.trans_eq rc.symm)
  have top : scale v≤(root v)^2 := (pow_le_pow_iff_left₀ sp.le (sq_nonneg _) (by decide : 2≠0)).mp (by
    calc
      (scale v)^2 = v*log v := sq
      _ ≤ v*root v := mul_le_mul_of_nonneg_left lv vp.le
      _ = ((root v)^2)^2 := by calc
        v*root v = (root v)^3*root v := congrArg (fun a : ℝ => a*root v) rc.symm
        _ = _ := by ring)
  have low : sqrt v≤alpha*scale v := by
    rw [sqrt_le_iff]
    refine ⟨sy.le,?_⟩
    rw [mul_pow,sq]
    have a : (1/4:ℝ)≤alpha^2 := by norm_num [alpha]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lg (sq_nonneg alpha)) vp.le,
      mul_le_mul_of_nonneg_right a vp.le]
  have rlow : root v≤sqrt v := (pow_le_pow_iff_left₀ rv (sqrt_nonneg _) (by decide : 2≠0)).mp (by
    rw [sq_sqrt vp.le]
    calc
      (root v)^2 ≤ (root v)^2*root v := le_mul_of_one_le_right (sq_nonneg _) r1
      _ = v := by simpa only [pow_succ _ 2] using rc)
  refine ⟨rlow.trans low,(mul_le_of_le_one_left sp.le (by norm_num [alpha])).trans top,?_⟩
  have divle : v/(alpha*scale v)≤sqrt v := (div_le_iff₀ sy).mpr (by
    calc
      v = sqrt v*sqrt v := (mul_self_sqrt vp.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left low (sqrt_nonneg v))
  have logle := log_le_log (div_pos vp sy) divle
  rw [log_sqrt vp.le] at logle
  have bound := mul_le_mul_of_nonneg_left logle (div_nonneg vp.le sy.le)
  refine bound.trans_eq ?_
  field_simp [sp.ne',ap.ne']
  norm_num [alpha,beta] at *
  nlinarith only [sq]

private theorem scaleMono {x y : ℝ} (x1 : 1≤x) (xy : x≤y) : scale x≤scale y := by
  have xp := zero_lt_one.trans_le x1
  exact sqrt_le_sqrt (mul_le_mul xy (log_le_log xp xy) (log_nonneg x1) (xp.le.trans xy))

private theorem ordersMono {a b p : ℕ} (ab : a≤b) : orders a p⊆orders b p := by
  intro n hn
  obtain ⟨lo,hi,odd,sm⟩ := memOrders.mp hn
  exact memOrders.mpr ⟨lo,hi,odd,Nat.mem_smoothNumbers'.mpr (fun l prime dvd =>
    (Nat.mem_smoothNumbers'.mp sm l prime dvd).trans_le (Nat.succ_le_succ ab))⟩

/-- The prime-independent exceptional set printed in the paper. The band
may be any subset of integers in the octave, including all its primes. -/
theorem octave (rh : RiemannHypothesis) : ∀ᶠ v : ℝ in atTop,∀band : Finset ℕ,
    (∀p∈band,exp v≤(p:ℝ) ∧ (p:ℝ)≤2*exp v) →
    ((band.filter bad).card:ℝ)≤65536*exp (3*v/4) := by
  filter_upwards [RecognitionDensity.shifted rh (by norm_num : (0:ℝ)<1/1000000),
    RecognitionTarget.freqEventually,eventually_ge_atTop (1000000000000:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 4] with v count cube big lg
  have v1 : 1≤v := by linarith only [big]
  have vp := zero_lt_one.trans_le v1
  obtain ⟨low,high,loss⟩ := parameters v1 lg cube
  have sp : 0<scale v := sqrt_pos.mpr (mul_pos vp (by linarith only [lg]))
  have sq : (scale v)^2=v*log v := sq_sqrt (mul_nonneg vp.le (by linarith only [lg]))
  have sBig : 1000000≤scale v := (pow_le_pow_iff_left₀ (by norm_num) sp.le (by decide : 2≠0)).mp
    (by nlinarith only [sq,mul_le_mul_of_nonneg_left lg vp.le,big])
  intro band place
  apply le_trans _ (count (alpha*scale v) low high band place)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro p hp
  obtain ⟨pin,fail⟩ := mem_filter.mp hp
  obtain ⟨pl,pu⟩ := place p pin
  have pp : 0<(p:ℝ) := (exp_pos _).trans_le pl
  have lv : v≤log (p:ℝ) := by simpa only [log_exp] using log_le_log (exp_pos v) pl
  have sm := scaleMono v1 lv
  have cut : ⌊exp (alpha*scale v)⌋₊≤cutoff p :=
    (Nat.floor_le_ceil _).trans (Nat.ceil_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left sm (by norm_num [alpha]))))
  refine mem_filter.mpr ⟨pin,((Nat.cast_le.mpr (card_le_card (ordersMono cut)) : ((orders _ p).card:ℝ)≤_)).trans_lt
    ((show ((orders (cutoff p) p).card:ℝ)<_ from fail).trans_le ?_)⟩
  rw [←exp_log (sqrt_pos.mpr pp),←exp_add,←exp_log (sqrt_pos.mpr (exp_pos v)),←exp_add,exp_le_exp,
    log_sqrt pp.le,log_sqrt (exp_pos v).le,log_exp]
  have up := log_le_log pp pu
  rw [log_mul (by norm_num : (2:ℝ)≠0) (exp_pos _).ne',log_exp] at up
  have pref := mul_le_mul_of_nonneg_left sm (show 0≤beta+slack by norm_num [beta,slack])
  have rate := mul_le_mul_of_nonneg_left loss (by norm_num : (0:ℝ)≤1+1/1000000)
  have logtwo := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num [beta,slack] at pref rate ⊢
  linarith only [pref,rate,logtwo,up,sBig]

def ratio : ℝ := exp (-(log 2)/4)

private theorem ratioPow (i : ℕ) : ratio^i=exp (-((i:ℝ)*log 2)/4) := by
  rw [ratio,←exp_nat_mul]
  congr 1
  ring

/-- Summing the exceptional weights over every intermediate octave. -/
theorem reciprocal (rh : RiemannHypothesis) : ∀ᶠ a : ℕ in atTop,∀b : ℕ,∀S : Finset ℕ,
    (∀p∈S,2^a≤p ∧ p≤2^b) →
    (∑p∈S.filter bad,(1:ℝ)/(p:ℝ))≤(65536/(1-ratio))*ratio^a := by
  obtain ⟨v₀,count⟩ := eventually_atTop.mp (octave rh)
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun a : ℕ => (a:ℝ)) atTop atTop).eventually_ge_atTop (v₀/log 2)] with a big
  intro b S bounds
  let E := S.filter bad
  let K := Ico a (b+1)
  have base : ∀p∈E,a≤Nat.log 2 p ∧ Nat.log 2 p≤b := by
    intro p hp
    obtain ⟨lo,hi⟩ := bounds p (mem_filter.mp hp).1
    exact ⟨Nat.le_log_of_pow_le (by decide) lo,(Nat.log_mono_right hi).trans_eq (Nat.log_pow (by decide) _)⟩
  have mapped (p : ℕ) (hp : p∈E) : Nat.log 2 p∈K := mem_Ico.mpr ⟨(base p hp).1,by have := (base p hp).2;omega⟩
  have one (i : ℕ) (hi : i∈K) :
      (∑p∈E.filter (fun p => Nat.log 2 p=i),(1:ℝ)/(p:ℝ))≤65536*ratio^i := by
    let v : ℝ := (i:ℝ)*log 2
    let B := E.filter (fun p => Nat.log 2 p=i)
    have v0 : v₀≤v := (div_le_iff₀ l2).mp big |>.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp hi).1) l2.le)
    have power : exp v=((2^i:ℕ):ℝ) := by simp only [v,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),Nat.cast_pow,Nat.cast_ofNat]
    have place (p : ℕ) (hp : p∈B) : exp v≤(p:ℝ) ∧ (p:ℝ)≤2*exp v := by
      obtain ⟨he,eq⟩ := mem_filter.mp hp
      have pp : 0<p := (pow_pos (by decide : 0<(2:ℕ)) a).trans_le (bounds p (mem_filter.mp he).1).1
      rw [power,←eq]
      constructor
      · exact_mod_cast Nat.pow_log_le_self 2 pp.ne'
      · have l := (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le
        rw [pow_succ,mul_comm] at l
        exact_mod_cast l
    have eq : B.filter bad=B := filter_true_of_mem (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    have cnt := count v v0 B place
    rw [eq] at cnt
    have wt (p : ℕ) (hp : p∈B) : (1:ℝ)/(p:ℝ)≤1/exp v := by
      exact div_le_div_of_nonneg_left zero_le_one (exp_pos _) (place p hp).1
    calc
      _ ≤ ∑_p∈B, (1:ℝ)/exp v := sum_le_sum wt
      _ = (B.card:ℝ)/exp v := by simp [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ (65536*exp (3*v/4))/exp v := div_le_div_of_nonneg_right cnt (exp_pos _).le
      _ = 65536*ratio^i := by rw [ratioPow,mul_div_assoc,←exp_sub];congr 2;dsimp only [v];ring
  change (∑p∈E,(1:ℝ)/(p:ℝ))≤_
  rw [←sum_fiberwise_of_maps_to mapped]
  apply (sum_le_sum one).trans
  rw [←mul_sum]
  have lt : ratio<1 := (exp_lt_one_iff.mpr (by linarith only [l2]))
  have bd := geom_sum_Ico_le_of_lt_one (exp_pos (-(log 2)/4)).le lt (m:=a) (n:=b+1)
  exact (mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ)≤65536)).trans_eq (by unfold ratio;ring)

end NumericalPrimeBands

#print axioms NumericalPrimeBands.octave
#print axioms NumericalPrimeBands.reciprocal
