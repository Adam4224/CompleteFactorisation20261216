module

public import TiltedFrequencies
public import RecognitionSchedule
public import RecognitionScale
public import RecognitionStripError
public import ArithmeticStripSource

@[expose] public section

/-! Astra 6.2. The intermediate frequency bound at the actual saddle
band, using the Riemann hypothesis and no input about smooth integers. -/
noncomputable section
namespace TiltedPrimeBand
open Real Finset Filter TiltedEuler TiltedDamping TiltedFrequencies DyadicSaddle
open scoped Classical BigOperators Topology

def L (u : ℝ) := Real.log (8*u)
def q (u : ℝ) := 1/(256*L u)
def width (Y u : ℝ) := Y*q u

theorem endpoint {y : ℕ} (yp : 0<y) {u β : ℝ} (bp : 1/2≤β) (bo : β≤1)
    (log4 : Real.log 4≤Real.log y) (saddle : pressure y β=u*Real.log y) :
    u≤8*tilt y β := by
  have ly := Real.log_pos (by norm_num : (1:ℝ)<4)
  have lo := low y y yp β bp bo
  have all : (y+1).primesBelow.filter (fun p => p≤y)=(y+1).primesBelow := filter_true_of_mem
    (fun p hp => Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hp).1)
  rw [all] at lo;change pressure y β≤_ at lo
  rw [saddle] at lo
  apply (mul_le_mul_iff_left₀ (ly.trans_le log4)).mp
  have tz : 0≤tilt y β := (Real.exp_pos _).le
  nlinarith only [lo,mul_le_mul_of_nonneg_left log4 tz]

theorem relativeTilt {y : ℕ} {u β : ℝ} (lp : 0<L u) (bo : β≤1)
    (flat : (1-β)*Real.log y≤32*L u) :
    let Y := Real.log y
    let w := width Y u
    let a := ⌊Real.exp (Y-2*w)⌋₊
    ∀p : PrimeCharacteristic.primes a y,tilt y β≤2*tilt p β := by
  intro Y w a p
  obtain ⟨mem,_⟩ := mem_filter.mp p.property
  obtain ⟨floor,_⟩ := mem_Ioc.mp mem
  have lp₁ : Y-2*w≤Real.log (p:ℕ) := by
    have fall : Real.exp (Y-2*w)<((p:ℕ):ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp floor
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) fall.le
  have loss : (1-β)*(2*w)≤1/4 := by
    change (1-β)*(2*(Y*(1/(256*L u))))≤1/4
    have scaled := mul_le_mul_of_nonneg_right flat (show 0≤2/(256*L u) by positivity)
    have e : (32*L u)*(2/(256*L u))=1/4 := by field_simp [lp.ne'] <;> ring
    convert scaled.trans e.le using 1;ring
  have le := mul_le_mul_of_nonneg_left lp₁ (sub_nonneg.mpr bo)
  have diff : (1-β)*Y≤(1-β)*Real.log (p:ℕ)+1/4 := by nlinarith only [le,loss]
  have ex := Real.exp_le_exp.mpr diff
  rw [Real.exp_add] at ex
  have ch := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1:ℝ)/4<1)
  have e2 : Real.exp (1/4)≤2 := by norm_num at ch;linarith only [ch]
  exact ex.trans ((mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le).trans_eq (mul_comm _ _))

theorem compareWeight {y : ℕ} {u β : ℝ} (lp : 0<L u) (bo : β≤1)
    (yp' : 0<Real.log y) (tail : u≤8*tilt y β) (flat : (1-β)*Real.log y≤32*L u) :
    let Y := Real.log y
    let w := width Y u
    let a := ⌊Real.exp (Y-2*w)⌋₊
    ∀p : PrimeCharacteristic.primes a y,(u*q u/8)*PrimeIntervalCount.logWeight w p≤atom β p := by
  intro Y w a p
  obtain ⟨mem,pp⟩ := mem_filter.mp p.property
  have ppos : 0<((p:ℕ):ℝ) := by exact_mod_cast pp.pos
  have lp₂ : Real.log (p:ℕ)≤Y := Real.log_le_log ppos (Nat.cast_le.mpr (mem_Ioc.mp mem).2)
  have qpos : 0<q u := div_pos zero_lt_one (mul_pos (by norm_num) lp)
  have wp : 0<w := mul_pos yp' qpos
  have ratio := relativeTilt lp bo flat p
  have point : u≤16*tilt p β := by linarith only [tail,ratio]
  have actual : tilt p β=(p:ℕ)*atom β p := by rw [tilt,sub_mul,one_mul,Real.exp_sub,Real.exp_log ppos,atom,neg_mul,Real.exp_neg,div_eq_mul_inv]
  rw [actual] at point
  change (u*q u/8)*(Real.log (p:ℕ)/(2*w*(p:ℕ)))≤atom β p
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos (mul_pos (by norm_num) wp) ppos)]
  have apos : 0≤atom β (p:ℕ) := (Real.exp_pos _).le
  have bound := mul_le_mul point lp₂ (Real.log_natCast_nonneg _) (by positivity)
  have scaled := mul_le_mul_of_nonneg_right bound qpos.le
  dsimp only [w,width]
  nlinarith only [scaled]

theorem fromZeros (rh : RiemannHypothesis) {Y b w : ℝ} (yp : 1≤Y) (wp : 1≤w)
    (wb : w≤b/100) (bv : b≤Y) (sum : b+w≤2*Y) (s8 : 8≤Real.exp (b/100))
    (poly : (16+8*PrimeStripTransfer.constant DiscStripSource.scale)*(Y+1)^2≤Real.exp (b/100))
    {v : ℝ} (freq : |v|≤Real.exp Y) :
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    ‖bandSum a c w b v-(PrimeIntervalSupply.sinc (w*v):ℂ)‖≤1/(Real.exp (b/100))^46 := by
  intro a c
  let C := DiscStripSource.scale
  let T := Real.exp Y
  let W := PrimeStripTransfer.W C T c
  have cz : 0≤C := DiscStripSource.scaleNonneg
  have kpos : 0≤PrimeStripTransfer.constant C := by unfold PrimeStripTransfer.constant;have := MangoldtStrip.dpos;have := MangoldtStrip.growthPos;positivity
  have cp : (c:ℝ)≤Real.exp (2*Y) := (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr sum)
  have pol := (RecognitionScale.polynomial yp (Real.exp_pos Y).le
    (Real.exp_le_exp.mpr (by linarith only [yp] : Y≤2*Y)) kpos c cp).trans poly
  have est := RecognitionStripError.actual (C:=C) (T:=T) (δ:=0) cz (Real.exp_pos _).le wp wb bv s8 (by rw [mul_zero];exact (Real.exp_pos _).le) pol
  have ap : 0<a := Nat.floor_pos.mpr (Real.one_le_exp (by linarith only [wp,wb]))
  have ch := PrimeCharacteristic.characteristic v b w (zero_lt_one.trans_le wp) W
    (PrimeStripTransfer.Wnonneg cz (Real.exp_pos _).le _) ap
    (fun _ hn => PrimeStripTransfer.bandOfSource cz (ArithmeticStripSource.principalStrip rh) ap freq hn)
  exact ch.trans est.2.1

end TiltedPrimeBand
#print axioms TiltedPrimeBand.compareWeight
#print axioms TiltedPrimeBand.fromZeros
