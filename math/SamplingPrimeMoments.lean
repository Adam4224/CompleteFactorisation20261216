module

public import SamplingPrimeReciprocal

@[expose] public section

/-! Astra 6.2. Remove the logarithmic sampling weights and keep the
original rational sampling law's exact reciprocal moments. -/
noncomputable section
namespace SamplingPrimeMoments
open Filter Finset Real FifthIncoming
open SamplingPrimeThetaMoment SamplingPrimeReciprocal
open scoped BigOperators Classical Topology

def raw (M j : ℕ) : ℝ := (∑ p∈fieldPrimes M,log (M:ℝ)*(value M p)^j)/(M:ℝ)

theorem weightBounds (M p j : ℕ) (j2 : j≤2) (big : 8≤M) (hp : p∈fieldPrimes M) :
    0≤log (M:ℝ)-log p ∧ log (M:ℝ)-log p≤log 2 ∧ 0≤(value M p)^j ∧ (value M p)^j≤4 := by
  have posM : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have lo : low M<p := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hi : p≤M := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have x : ((low M:ℕ):ℝ)≤(p:ℝ)-1 := by
    have h : ((low M:ℕ):ℝ)+1≤p := by exact_mod_cast (Nat.succ_le_of_lt lo)
    linarith
  have y := (lowest M big).trans x
  have p0 : (0:ℝ)<p := by linarith
  have le : (p:ℝ)≤M := by exact_mod_cast hi
  have lb : log ((M:ℝ)/2)≤log (p:ℝ) := log_le_log (half_pos posM) (by linarith)
  rw [log_div posM.ne' (by norm_num : (2:ℝ)≠0)] at lb
  refine ⟨sub_nonneg.mpr (log_le_log p0 le),by linarith only [lb],?_,?_⟩
  · unfold value
    exact pow_nonneg (div_nonneg posM.le (by linarith)) _
  · unfold value
    have h : (M:ℝ)/((p:ℝ)-1)≤2 := (div_le_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)
    have k := pow_le_pow_left₀ (div_nonneg posM.le (by linarith : 0≤(p:ℝ)-1)) h (n:=j)
    exact k.trans (by interval_cases j <;> norm_num)

theorem raw0 (M : ℕ) : raw M 0=log (M:ℝ)*(fieldPrimes M).card/M := by
  simp only [raw,pow_zero,mul_one,sum_const,nsmul_eq_mul]
  ring

theorem rawError (M j : ℕ) (j2 : j≤2) (big : 8≤M) :
    0≤raw M j-density M j ∧ raw M j-density M j≤
      (8*log 2/log (M:ℝ))*density M 0 := by
  have pM : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have pL : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have log2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have eq : raw M j-density M j=(∑ p∈fieldPrimes M,(log (M:ℝ)-log p)*(value M p)^j)/(M:ℝ) := by
    simp only [raw,density,sub_mul,sum_sub_distrib,sub_div]
  have upper : raw M j-density M j≤(4*log 2)*(fieldPrimes M).card/M := by
    rw [eq]
    apply div_le_div_of_nonneg_right _ pM.le
    calc
      _ ≤ ∑ _p∈fieldPrimes M, (4:ℝ)*log 2 := by
        apply sum_le_sum
        intro p hp
        have h:=weightBounds M p j j2 big hp
        rw [mul_comm 4]
        exact mul_le_mul h.2.1 h.2.2.2 h.2.2.1 log2
      _ = _ := by simp only [sum_const,nsmul_eq_mul];ring
  have count : raw M 0≤2*density M 0 := by
    have cmp : ∀ p∈fieldPrimes M,log (M:ℝ)≤2*log p := by
      intro p hp
      have h := weightBounds M p 0 (by decide) big hp
      have log4 := log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤(M:ℝ) by exact_mod_cast (show 4≤M by omega))
      rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (2:ℝ)≠0)] at log4
      linarith only [h.2.1,log4]
    simp only [raw,density,pow_zero,mul_one,←mul_div_assoc, mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum cmp) pM.le
  constructor
  · rw [eq]
    exact div_nonneg (sum_nonneg fun p hp=>
      mul_nonneg (weightBounds M p j j2 big hp).1 (weightBounds M p j j2 big hp).2.2.1) pM.le
  · have eq2 : (4*log 2)*(fieldPrimes M).card/(M:ℝ)=(4*log 2/log (M:ℝ))*raw M 0 := by
      rw [raw0]
      field_simp
    rw [eq2] at upper
    exact upper.trans ((mul_le_mul_of_nonneg_left count (by positivity : 0≤4*log 2/log (M:ℝ))).trans_eq (by ring))

theorem thetaLimit (rh : RiemannHypothesis) (j : ℕ) (j2 : j≤2) :
    Tendsto (fun M=>density M j) atTop (𝓝 (limit j)) := by
  have p : Tendsto (fun M : ℕ=>8*(M:ℝ)^(-1/4:ℝ)) atTop (𝓝 0) := by
    convert ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 8 using 1 <;> norm_num
  have diff : Tendsto (fun M=>density M j-reference M j) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using transfer rh j j2) p
  convert diff.add (refLimit j j2) using 1 <;> simp

theorem rawLimit (rh : RiemannHypothesis) (j : ℕ) (j2 : j≤2) :
    Tendsto (fun M=>raw M j) atTop (𝓝 (limit j)) := by
  have logInf : Tendsto (fun M : ℕ=>log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have s : Tendsto (fun M : ℕ=>8*log 2/log (M:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp logInf).const_mul (8*log 2)
  have error : Tendsto (fun M=>raw M j-density M j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using s.mul (thetaLimit rh 0 (by decide)))
    filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
    have h := rawError M j j2 hM
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  convert error.add (thetaLimit rh j j2) using 1 <;> simp

theorem minute (M : ℕ) (big : 8≤M) (j : ℕ) :
    moment M j=raw M j/raw M 0 := by
  simp only [moment,raw,←mul_sum]
  have m0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have ml : log (M:ℝ)≠0 := (log_pos (by exact_mod_cast (show 1<M by omega))).ne'
  by_cases f : (fieldPrimes M).card=0
  · simp [f]
  · have card0 : ((fieldPrimes M).card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr f
    field_simp [m0,ml,card0] <;> simp only [sum_const,nsmul_eq_mul,mul_one] <;> ring

theorem momentLimit (rh : RiemannHypothesis) (j : ℕ) (j2 : j≤2) :
    Tendsto (fun M=>moment M j) atTop (𝓝 (limit j/(1/4))) := by
  have z : Tendsto (fun M=>raw M 0) atTop (𝓝 (1/4)) := rawLimit rh 0 (by decide)
  refine ((rawLimit rh j j2).div z (by norm_num)).congr' ?_
  filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
  exact (minute M hM j).symm

theorem originalMoment (M j : ℕ) (hr : 0<(offsets M).card) :
    originalMean M (fun Q _=> (value M Q)^j)=moment M j := by
  unfold originalMean envSize moment
  simp only [sum_const,nsmul_eq_mul,←mul_sum]
  have h : (0:ℝ)<(offsets M).card := by exact_mod_cast hr
  by_cases n : (fieldPrimes M).card=0
  · simp [n]
  · field_simp [h.ne']

theorem actual (rh : RiemannHypothesis) :
    Tendsto (fun M=>originalMean M (fun Q _=>value M Q)) atTop (𝓝 (4*log (4/3))) ∧
      Tendsto (fun M=>originalMean M (fun Q _=>(value M Q)^2)) atTop (𝓝 (4/3)) := by
  constructor
  · have lim := momentLimit rh 1 (by decide)
    simp only [limit,one_ne_zero,if_false,if_true] at lim
    convert lim.congr' (show ∀ᶠ M : ℕ in atTop,
      moment M 1=originalMean M (fun Q _=>value M Q) by
      filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
      have hp : 0<(offsets M).card := by unfold offsets; rw [Nat.card_Ioc]; omega
      simpa only [pow_one] using (originalMoment M 1 hp).symm) using 1
    ring_nf
  · have lim := momentLimit rh 2 (by decide)
    simp only [limit,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false] at lim
    convert lim.congr' (show ∀ᶠ M : ℕ in atTop,
      moment M 2=originalMean M (fun Q _=>(value M Q)^2) by
      filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
      have hp : 0<(offsets M).card := by unfold offsets; rw [Nat.card_Ioc]; omega
      exact (originalMoment M 2 hp).symm) using 1
    norm_num

end SamplingPrimeMoments
#print axioms SamplingPrimeMoments.actual
