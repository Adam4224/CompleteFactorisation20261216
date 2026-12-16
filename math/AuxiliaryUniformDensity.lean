module

public import AuxiliaryPrintedScales

@[expose] public section

/-! Astra 6.2. Sharp smooth-number cost on an entire auxiliary box.
Upper and lower endpoint envelopes allow every integer tag and radius
at once, with any fixed strict reserve. -/
noncomputable section
namespace AuxiliaryUniformDensity
open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open scoped Topology
set_option maxRecDepth 5500
set_option maxHeartbeats 1000000

def Y (e : ℕ→ℕ) (N : ℕ) := log (((2^(e N):ℕ):ℝ))
def index (e : ℕ→ℕ) (N : ℕ) (z : ℝ) := log z/Y e N

theorem axesBoth (a b ε T : ℝ) (ap : 0<a) (bp : 0<b) (ep : 0<ε)
    (lo hi : ℕ→ℝ) (e : ℕ→ℕ)
    (loScale : Tendsto (fun N => lo N/workScale N) atTop (𝓝 a))
    (hiScale : Tendsto (fun N => hi N/workScale N) atTop (𝓝 a))
    (yScale : Tendsto (fun N => Y e N/H N) atTop (𝓝 b)) :
    ∀ᶠ N : ℕ in atTop,∀z : ℝ,0<z → lo N≤log z → log z≤hi N →
      let u := index e N z
      a/b/2*rootScale N≤u ∧ 64≤e N ∧ T≤u ∧ u≤(a/b+ε)*rootScale N ∧ u≤Y e N ∧ Y e N≤u^4 ∧ z=exp (u*Y e N) := by
  let L := a/b/2
  let U := a/b+ε
  have lp : 0<L := half_pos (div_pos ap bp)
  have l := (loScale.div yScale bp.ne').eventually (lt_mem_nhds (half_lt_self (div_pos ap bp)))
  have u := (hiScale.div yScale bp.ne').eventually (gt_mem_nhds (lt_add_of_pos_right _ ep))
  have yl := yScale.eventually (lt_mem_nhds (half_lt_self bp))
  have yh := yScale.eventually (gt_mem_nhds (show b<2*b by linarith only [bp]))
  filter_upwards [l,u,yl,yh,scaleTop.eventually_ge_atTop 1,scaleTop.eventually_ge_atTop (T/L),
    scaleTop.eventually_ge_atTop (4*b/L^4),lamTop.eventually_ge_atTop (U/(b/2)),
    timeTop.eventually_ge_atTop (64/(b/2)),geometry,powers 1] with N low high lb ub x1 xT x4 lamU H64 g lpw
  intro z zp zlo zhi t
  let x := rootScale N
  let A := Y e N
  have xp : 0<x := zero_lt_one.trans_le x1
  have Hp : 0<H N := mul_pos xp (zero_lt_one.trans_le g.2.1)
  have wp : 0<workScale N := mul_pos xp Hp
  have al : (b/2)*H N≤A := ((lt_div_iff₀ Hp).mp lb).le
  have ah : A≤(2*b)*H N := ((div_lt_iff₀ Hp).mp ub).le
  have a0 : 0<A := (mul_pos (half_pos bp) Hp).trans_le al
  have ratio (v : ℝ) : (v/workScale N)/(A/H N)=(v/A)/x := by
    change (v/(x*H N))/(A/H N)=_
    field_simp [xp.ne',Hp.ne',a0.ne'] <;> ring
  change L<(lo N/workScale N)/(A/H N) at low
  change (hi N/workScale N)/(A/H N)<U at high
  rw [ratio] at low high
  have lcost : L*x≤t := ((lt_div_iff₀ xp).mp low).le.trans (div_le_div_of_nonneg_right zlo a0.le)
  have ucost : t≤U*x := (div_le_div_of_nonneg_right zhi a0.le).trans ((div_lt_iff₀ xp).mp high).le
  have thres := (div_le_iff₀ lp).mp xT
  have thres' : T≤t := thres.trans ((mul_comm _ _).le.trans lcost)
  have lim := (div_le_iff₀ (half_pos bp)).mp lamU
  have fit : t≤A := ucost.trans ((mul_le_mul_of_nonneg_right lim xp.le).trans
    ((show (lam N*(b/2))*x=(b/2)*H N by change _=(b/2)*(x*lam N);ring).le.trans al))
  rw [pow_one] at lpw
  change IntegerInputScales.L N≤x at lpw
  have lam := g.2.2.1.trans (mul_le_mul_of_nonneg_left lpw (by norm_num : (0:ℝ)≤2))
  have hcap := mul_le_mul_of_nonneg_left lam xp.le
  change H N≤x*(2*x) at hcap
  have lim4 := (div_le_iff₀ (pow_pos lp 4)).mp x4
  have reserve := mul_le_mul_of_nonneg_right lim4 (sq_nonneg x)
  have x34 := mul_le_mul_of_nonneg_right x1 (pow_nonneg xp.le 3)
  have bigger := mul_le_mul_of_nonneg_left x34 (pow_nonneg lp.le 4)
  have power := pow_le_pow_left₀ (mul_nonneg lp.le xp.le) lcost 4
  have bound4 : A≤t^4 := by
    have ah' := ah.trans (mul_le_mul_of_nonneg_left hcap (by linarith only [bp] : 0≤2*b))
    nlinarith only [ah',reserve,bigger,power]
  have bits : 64≤e N := by
    have eb : A=(e N:ℝ)*log 2 := by simp only [A,Y,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have p := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (e N))
    have h := (div_le_iff₀ (half_pos bp)).mp H64
    exact_mod_cast (show (64:ℝ)≤e N by linarith only [h,al,eb,p])
  refine ⟨lcost,bits,thres',ucost,fit,bound4,?_⟩
  change z=exp ((log z/A)*A)
  rw [div_mul_cancel₀ _ a0.ne',exp_log zp]

theorem axes (a b ε T : ℝ) (ap : 0<a) (bp : 0<b) (ep : 0<ε)
    (lo hi : ℕ→ℝ) (e : ℕ→ℕ)
    (loScale : Tendsto (fun N => lo N/workScale N) atTop (𝓝 a))
    (hiScale : Tendsto (fun N => hi N/workScale N) atTop (𝓝 a))
    (yScale : Tendsto (fun N => Y e N/H N) atTop (𝓝 b)) :
    ∀ᶠ N : ℕ in atTop,∀z : ℝ,0<z → lo N≤log z → log z≤hi N →
      let u := index e N z
      64≤e N ∧ T≤u ∧ u≤(a/b+ε)*rootScale N ∧ u≤Y e N ∧ Y e N≤u^4 ∧ z=exp (u*Y e N) := by
  filter_upwards [axesBoth a b ε T ap bp ep lo hi e loScale hiScale yScale] with N law
  exact fun z zp l h=>(law z zp l h).2

theorem density (rh : RiemannHypothesis) (a b ε : ℝ) (ap : 0<a) (bp : 0<b) (ep : 0<ε)
    (lo hi : ℕ→ℝ) (e : ℕ→ℕ)
    (loScale : Tendsto (fun N => lo N/workScale N) atTop (𝓝 a))
    (hiScale : Tendsto (fun N => hi N/workScale N) atTop (𝓝 a))
    (yScale : Tendsto (fun N => Y e N/H N) atTop (𝓝 b)) :
    ∀ᶠ N : ℕ in atTop,∀z : ℝ,0<z → lo N≤log z → log z≤hi N →
      exp (-((a/(3*b)+ε)*H N))≤SmoothRatios.Ψ (2^(e N)) z/z := by
  obtain ⟨T,major⟩ := FifthSharpDensity.fromIndex rh (a/b+ε) (ε/2) (add_pos (div_pos ap bp) ep) (half_pos ep)
  filter_upwards [major,axes a b ε T ap bp ep lo hi e loScale hiScale yScale,timeTop.eventually_gt_atTop 0]
    with N law win hp
  intro z zp zl zh
  obtain ⟨bits,thres,cap,low,high,equal⟩ := win z zp zl zh
  have m := law (index e N z) (e N) thres cap bits low high
  change exp (-(((a/b+ε)/3+ε/2)*H N))≤SmoothRatios.Ψ (2^e N) (exp (index e N z*Y e N))/(exp (index e N z*Y e N)) at m
  rw [←equal] at m
  apply le_trans (exp_le_exp.mpr ?_) m
  have s : (a/b+ε)/3+ε/2≤a/(3*b)+ε := by
    rw [show a/(3*b)=a/b/3 by ring];linarith only [ep]
  exact neg_le_neg (mul_le_mul_of_nonneg_right s hp.le)

end AuxiliaryUniformDensity
#print axioms AuxiliaryUniformDensity.density
