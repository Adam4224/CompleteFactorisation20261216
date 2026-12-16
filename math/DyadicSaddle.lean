module

public import PrimeHarmonic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Astra 6.2. Explicit control of the finite Euler-product saddle at
dyadic smoothness bounds, from elementary factorial estimates. -/
namespace DyadicSaddle
open Finset Real PrimeHarmonic
open scoped BigOperators Classical

def band (e : ℕ) := 2^(e/16)
def smallBand (e : ℕ) := 2^(e/32)
noncomputable def gram (p : ℕ) (β : ℝ) := Real.log p/(Real.exp (β*Real.log p)-1)
noncomputable def bend (p : ℕ) (β : ℝ) :=
  (Real.log p)^2*Real.exp (β*Real.log p)/(Real.exp (β*Real.log p)-1)^2
noncomputable def pressure (y : ℕ) (β : ℝ) := ∑ p∈(y+1).primesBelow, gram p β
noncomputable def curvature (y : ℕ) (β : ℝ) := ∑ p∈(y+1).primesBelow, bend p β
noncomputable def tilt (v : ℕ) (β : ℝ) := Real.exp ((1-β)*Real.log v)

theorem localBounds {p : ℕ} (pp : p.Prime) {β : ℝ} (bp : 1/2≤β) :
    Real.log p / p * tilt p β ≤ gram p β ∧
    gram p β ≤ 4*(Real.log p/p)*tilt p β ∧
    Real.log p * gram p β ≤ bend p β := by
  have pr : (2:ℝ)≤p := by exact_mod_cast pp.two_le
  have pz : 0<(p:ℝ) := by linarith
  have lp := Real.log_pos (show 1<(p:ℝ) by linarith)
  let a := Real.exp (β*Real.log p)
  have az : 1<a := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) lp)
  have four : (4:ℝ)/3≤a := by
    have two : (2:ℝ) ≤ a^2 := by
      have less := mul_le_mul_of_nonneg_right (show 1≤β+β by linarith) lp.le
      have b := Real.exp_le_exp.mpr (show Real.log p≤β*Real.log p+β*Real.log p by linarith)
      rw [Real.exp_log pz,Real.exp_add] at b
      exact pr.trans (by simpa only [a,pow_two] using b)
    nlinarith only [two,az,sq_nonneg (a-4/3)]
  have eq : tilt p β = (p:ℝ)/a := by
    dsimp [tilt,a]; rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log pz]
  have lt : 0<a-1 := by linarith
  have a0 : 0<a := lt_trans zero_lt_one az
  change _≤Real.log p/(a-1) ∧ Real.log p/(a-1)≤_ ∧ Real.log p*(Real.log p/(a-1))≤Real.log p^2*a/(a-1)^2
  rw [eq,show Real.log p/p*((p:ℝ)/a)=Real.log p/a by field_simp,show 4*(Real.log p/p)*((p:ℝ)/a)=4*Real.log p/a by field_simp]
  refine ⟨div_le_div_of_nonneg_left lp.le lt (by linarith),?_,?_⟩
  · rw [div_le_div_iff₀ lt a0]
    nlinarith only [mul_le_mul_of_nonneg_right four lp.le]
  · rw [le_div_iff₀ (sq_pos_of_pos lt)]
    rw [show Real.log p*(Real.log p/(a-1))*(a-1)^2=(Real.log p)^2*(a-1) by field_simp [sub_ne_zero.mpr az.ne'] <;> ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem dyadicScales (e : ℕ) (wide : 64≤e) :
    let y : ℕ := 2^e
    Real.log y/32 ≤ Real.log (band e) ∧ Real.log y/64 ≤ Real.log (smallBand e) ∧
    2*Real.log (smallBand e) ≤ Real.log (band e) ∧ Real.log 4 ≤ Real.log y := by
  intro y
  have logpow (k : ℕ) : Real.log ((2^k:ℕ):ℝ)=(k:ℝ)*Real.log 2 := by rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have lg : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have a : (e:ℝ) ≤ 32*(e/16:ℕ) := by exact_mod_cast (show e≤32*(e/16) by omega)
  have b : (e:ℝ) ≤ 64*(e/32:ℕ) := by exact_mod_cast (show e≤64*(e/32) by omega)
  have c : 2*((e/32:ℕ):ℝ)≤(e/16:ℕ) := by exact_mod_cast (show 2*(e/32)≤e/16 by omega)
  have d : (2:ℝ)≤e := by exact_mod_cast (show 2≤e by omega)
  have l4 : Real.log 4=2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1; norm_num
  dsimp only [y,band,smallBand]
  simp only [logpow,l4]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right a lg]
  refine ⟨?_,?_,mul_le_mul_of_nonneg_right d lg⟩
  · nlinarith only [mul_le_mul_of_nonneg_right b lg]
  · nlinarith only [mul_le_mul_of_nonneg_right c lg]

theorem high (e : ℕ) (wide : 64≤e) (β : ℝ) (bp : 1/2≤β) (bo : β≤1) :
    let y : ℕ := 2^e
    tilt (band e) β * (Real.log y/8) ≤ pressure y β := by
  intro y
  let E := (y+1).primesBelow
  let F := E.filter (fun p => band e<p)
  have sub : F⊆E := filter_subset _ _
  have base := PrimeHarmonic.dyadicBand e wide
  have fromH := mul_le_mul_of_nonneg_left base (Real.exp_pos ((1-β)*Real.log (band e))).le
  change tilt (band e) β*(Real.log y/8)≤tilt (band e) β*∑ p∈F,Real.log p/(p:ℝ) at fromH
  rw [mul_sum] at fromH
  have each (p) (pf : p∈F) : tilt (band e) β*(Real.log p/p)≤gram p β := by
    have pp := Nat.prime_of_mem_primesBelow (sub pf)
    have bpos : 0<(band e:ℝ) := by exact_mod_cast (pow_pos (by decide : 0<2) (e/16))
    have le := Real.log_le_log bpos (show (band e:ℝ)≤(p:ℝ) by exact_mod_cast (mem_filter.mp pf).2.le)
    have t := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr bo))
    have lp := Real.log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ)≤p)
    exact (mul_le_mul_of_nonneg_right t (div_nonneg lp (Nat.cast_nonneg p))).trans
      (by simpa only [mul_comm,tilt] using (localBounds pp bp).1)
  exact (fromH.trans (sum_le_sum each)).trans (sum_le_sum_of_subset_of_nonneg sub (fun p pe _ =>
    le_trans (mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow pe).one_lt.le)) (Nat.cast_nonneg p))
      (Real.exp_pos _).le) (localBounds (Nat.prime_of_mem_primesBelow pe) bp).1))

theorem gramNonneg {p : ℕ} (pp : p.Prime) {β : ℝ} (bp : 1/2≤β) : 0≤gram p β :=
  (mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast pp.one_lt.le)) (Nat.cast_nonneg p))
    (Real.exp_pos _).le).trans (localBounds pp bp).1

theorem low (y c : ℕ) (cp : 0<c) (β : ℝ) (bp : 1/2≤β) (bo : β≤1) :
    ∑ p∈(y+1).primesBelow.filter (fun p => p≤c),gram p β ≤
      4*tilt c β*(Real.log c+Real.log 4) := by
  let E := (y+1).primesBelow.filter (fun p => p≤c)
  have sub : E⊆(c+1).primesBelow := by
    intro p hp; exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (mem_filter.mp hp).2,
      Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1⟩
  have each (p) (hp : p∈E) : gram p β≤(4*tilt c β)*(Real.log p/p) := by
    have pp := Nat.prime_of_mem_primesBelow (sub hp)
    have le := Real.log_le_log (show 0<(p:ℝ) by exact_mod_cast pp.pos)
      (show (p:ℝ)≤(c:ℝ) by exact_mod_cast (mem_filter.mp hp).2)
    have ti : tilt p β≤tilt c β := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr bo))
    have wz : 0≤4*(Real.log p/p) := mul_nonneg (by norm_num) (div_nonneg
      (Real.log_nonneg (by exact_mod_cast pp.one_lt.le)) (Nat.cast_nonneg p))
    exact (localBounds pp bp).2.1.trans ((mul_le_mul_of_nonneg_left ti wz).trans_eq (by ring))
  have sumB := sum_le_sum each
  rw [← mul_sum] at sumB
  have sup : (∑ p∈E,Real.log p/(p:ℝ))≤H c := sum_le_sum_of_subset_of_nonneg sub
    (fun p hp _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)) (Nat.cast_nonneg p))
  exact sumB.trans (mul_le_mul_of_nonneg_left (sup.trans (PrimeHarmonic.upper c cp)) (mul_nonneg (by norm_num) (Real.exp_pos _).le))

theorem existsSaddle (e : ℕ) (wide : 64≤e) (u : ℝ) (large : 2048≤u)
    (range : 8*u≤tilt (band e) (3/4)) :
    let y : ℕ := 2^e
    ∃β∈Set.Icc (3/4:ℝ) 1, pressure y β=u*Real.log y := by
  intro y
  have yp : 0<y := pow_pos (by decide) _
  have ly : 0≤Real.log y := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt yp))
  have lo := high e wide (3/4) (by norm_num) (by norm_num)
  have l4 := (dyadicScales e wide).2.2.2
  have lower : u*Real.log y≤pressure y (3/4) :=
    (le_trans (by nlinarith only [mul_le_mul_of_nonneg_right range ly] : u*Real.log y≤tilt (band e) (3/4)*(Real.log y/8)) lo)
  have upper := low y y yp 1 (by norm_num) le_rfl
  have all : (y+1).primesBelow.filter (fun p => p≤y)=(y+1).primesBelow := filter_true_of_mem
    (fun p hp => Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hp).1)
  rw [all] at upper
  simp only [tilt,sub_self,zero_mul,Real.exp_zero,mul_one] at upper
  change pressure y 1≤4*(Real.log y+Real.log 4) at upper
  have top : pressure y 1≤u*Real.log y := by
    change Real.log 4≤Real.log y at l4
    nlinarith only [upper,l4,mul_le_mul_of_nonneg_right large ly,ly]
  have cont : ContinuousOn (pressure y) (Set.Icc (3/4:ℝ) 1) := by
    apply continuousOn_finsetSum _
    intro p hp β hb
    apply ContinuousAt.continuousWithinAt
    have pp := Nat.prime_of_mem_primesBelow hp
    have lp := Real.log_pos (show 1<(p:ℝ) by exact_mod_cast pp.one_lt)
    exact continuousAt_const.div ((Real.continuous_exp.continuousAt.comp
      (continuousAt_id.mul continuousAt_const)).sub continuousAt_const)
      (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) hb.1) lp)).ne')
  exact intermediate_value_Icc' (show (3/4:ℝ)≤1 by norm_num) cont ⟨top,lower⟩

theorem steep (e : ℕ) (wide : 64≤e) (u β : ℝ) (large : 2048≤u) (bp : 1/2≤β) (bo : β≤1)
    (saddle : pressure (2^e) β=u*Real.log ((2^e:ℕ):ℝ)) :
    let y : ℕ := 2^e
    (1-β)*Real.log y ≤ 32*Real.log (8*u) ∧
    u*(Real.log y)^2/128 ≤ curvature y β := by
  intro y
  let c := smallBand e
  let b := band e
  have yp : 1<y := one_lt_pow₀ (by decide) (by omega : e≠0)
  have ly := Real.log_pos (show 1<(y:ℝ) by exact_mod_cast yp)
  have scales := dyadicScales e wide
  have hb : Real.log y/32≤Real.log b := scales.1
  have hc : Real.log y/64≤Real.log c := scales.2.1
  have two : 2*Real.log c≤Real.log b := scales.2.2.1
  have l4 : Real.log 4≤Real.log y := scales.2.2.2
  have hi := high e wide β bp bo
  change tilt b β*(Real.log y/8)≤pressure y β at hi
  change pressure y β=u*Real.log y at saddle
  rw [saddle] at hi
  have tb : tilt b β≤8*u := le_of_mul_le_mul_right (by nlinarith only [hi] : tilt b β*Real.log y≤8*u*Real.log y) ly
  have L := Real.log_le_log (Real.exp_pos _) tb
  rw [Real.log_exp] at L
  constructor
  · nlinarith only [L,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr bo)]
  have cs : tilt c β ^ 2≤8*u := by
    have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left two (sub_nonneg.mpr bo))
    have eq : tilt c β^2=Real.exp ((1-β)*(2*Real.log c)) := by
      rw [show (1-β)*(2*Real.log c)=(1-β)*Real.log c+(1-β)*Real.log c by ring,Real.exp_add,pow_two]; rfl
    rw [eq]; exact ex.trans tb
  have tc : 16*tilt c β≤u := by
    by_contra! fail
    have uz : 0≤u := by linarith
    have less := mul_self_lt_mul_self uz fail
    nlinarith only [less,cs,mul_le_mul_of_nonneg_right large uz]
  have cp : 0<c := pow_pos (by decide) _
  have cy : c≤y := Nat.pow_le_pow_right (by decide) (Nat.div_le_self e 32)
  have lc := Real.log_le_log (show 0<(c:ℝ) by exact_mod_cast cp) (show (c:ℝ)≤y by exact_mod_cast cy)
  have lowp := low y c cp β bp bo
  have tl := Real.exp_pos ((1-β)*Real.log c)
  change 0<tilt c β at tl
  have bot : (∑ p∈(y+1).primesBelow.filter (fun p => p≤c),gram p β) ≤ (u/2)*Real.log y := by
    nlinarith only [lowp,mul_le_mul_of_nonneg_left lc tl.le,mul_le_mul_of_nonneg_left l4 tl.le,mul_le_mul_of_nonneg_right tc ly.le]
  let E := (y+1).primesBelow
  let F := E.filter (fun p => ¬p≤c)
  have split := sum_filter_add_sum_filter_not E (fun p => p≤c) (fun p => gram p β)
  change _+(∑ p∈F,gram p β)=pressure y β at split
  have mass : (u/2)*Real.log y≤ ∑ p∈F,gram p β := by linarith only [bot,split,saddle]
  have comp (p) (ph : p∈F) : Real.log c * gram p β≤bend p β := by
    have pp := Nat.prime_of_mem_primesBelow (mem_filter.mp ph).1
    have lp := Real.log_le_log (show 0<(c:ℝ) by exact_mod_cast cp)
      (show (c:ℝ)≤p by exact_mod_cast (lt_of_not_ge (mem_filter.mp ph).2).le)
    exact (mul_le_mul_of_nonneg_right lp (gramNonneg pp bp)).trans (localBounds pp bp).2.2
  have cur := sum_le_sum comp
  rw [← mul_sum] at cur
  have cg : 0≤Real.log c := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt cp))
  have total : (∑ p∈F,bend p β)≤curvature y β := sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun p _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (sq_nonneg _))
  have capped := (mul_le_mul_of_nonneg_left mass cg).trans (cur.trans total)
  have pos : 0≤(u/2)*Real.log y := mul_nonneg (by linarith) ly.le
  nlinarith only [capped,mul_le_mul_of_nonneg_right hc pos]

end DyadicSaddle
#print axioms DyadicSaddle.localBounds
#print axioms DyadicSaddle.dyadicScales
#print axioms DyadicSaddle.high
#print axioms DyadicSaddle.existsSaddle
#print axioms DyadicSaddle.steep
