module

public import NativeJointRoutedBound
public import NativeMainTopProxySites

@[expose] public section

/-! Astra 6.2. The weighted exceptional scalar mass on the complete physical
upper source octave and its original bounded root tape. -/
noncomputable section
namespace NativeMainTopIncomingProxy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational
open FifthIncomingAllPrimes (Incoming incomingData)
open OriginalMainProxyMoment (rootMeanScale)
open OriginalUniformBandMix (rootMeanSum rootMeanMono rootMeanConst)
open OriginalSignedRootTape
open NativeMainTopProxySites (pointProxy pointBad K)
open NativeMainTopDenominator (pointDensity)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 9500000
set_option maxRecDepth 17000

def points (N q P Q r : ℕ) (t : ZMod q) : Finset (ℕ×ℕ) := sourcePoints q (y N) (M N) (V N) P Q r t

def proxySum {n : ℕ} (N q P Q r : ℕ) (t : ZMod q) (f : FieldIncidences.Form (n+2))
    (x : Fin (n+2)→ℤ) : ℝ := ∑v∈points N q P Q r t,pointProxy N q Q r f v x

def siteSum (N q P Q r : ℕ) (t : ZMod q) : ℝ :=
  ∑v∈points N q P Q r t,pointDensity N q Q r v

def fail (a z : ℝ) : ℝ := if a/32 < |z-a| then 1 else 0

private theorem fibre {ι : Type*} {j σ d : ℕ} (E : Set (Fin d→ℤ)) (jp : 0<j) (sp : 0<σ)
    (ep : 0<finiteMass j σ E) (S : Finset ι) (D : ι→ℝ) (U B : ι→(Fin d→ℤ)→ℝ)
    (K price : ℝ) (K0 : 0≤K) (p0 : 0≤price) (dens : ∀i∈S,0<D i)
    (err : ∀i∈S,finiteMean j σ E (B i)≤price) (bad0 : ∀i∈S,∀x,0≤B i x)
    (point : ∀i∈S,∀x,|U i x-D i|≤D i/64+K*D i*B i x) :
    finiteMean j σ E (fun x=>fail (∑i∈S,D i) (∑i∈S,U i x))≤64*K*price := by
  by_cases he : S.Nonempty
  · let a := ∑i∈S,D i
    let G := fun x=>∑i∈S,D i*B i x
    have ap : 0<a := sum_pos dens he
    have triangle (x : Fin d→ℤ) : |(∑i∈S,U i x)-a|≤a/64+K*G x := by
      dsimp only [a,G]
      rw [←sum_sub_distrib,sum_div,mul_sum,←sum_add_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi=>by rw [←mul_assoc];exact point i hi x))
    have pointFail (x : Fin d→ℤ) : fail a (∑i∈S,U i x)≤(64*K/a)*G x := by
      unfold fail
      split
      · rename_i far
        have h := triangle x
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ ap).mpr
        rw [one_mul]
        linarith only [h,far.le]
      · have G0 : 0≤G x := sum_nonneg (fun i hi=>mul_nonneg (dens i hi).le (bad0 i hi x))
        exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) K0) ap.le) G0
    have ex : finiteMean j σ E G≤a*price := by
      dsimp only [G,a]
      rw [rootMeanSum,sum_mul]
      exact sum_le_sum (fun i hi=>by rw [rootMeanScale];exact mul_le_mul_of_nonneg_left (err i hi) (dens i hi).le)
    have h := rootMeanMono sp jp E ep.le pointFail
    rw [rootMeanScale] at h
    apply (h.trans (mul_le_mul_of_nonneg_left ex (div_nonneg (mul_nonneg (by norm_num) K0) ap.le))).trans_eq
    field_simp [ap.ne'] <;> ring
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp only [sum_empty,fail,zero_div,sub_zero,abs_zero,lt_self_iff_false,if_false]
    rw [rootMeanConst E ep]
    exact mul_nonneg (mul_nonneg (by norm_num) K0) p0

theorem stretched (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, C*exp (-(69*ShortDescent.rate N))≤(D N)^(-7*B N) := by
  filter_upwards [Dtop.eventually (TiltedLimits.polylog 4096 4 (by norm_num : (0:ℝ)<13/100)),
    Dtop.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).eventually_ge_atTop (log C)),
    geometry,IntegerInputScales.bits] with N poly big geo bits
  have d := zero_lt_one.trans_le geo.1
  have lg : log (D N)≤L N := log_le_log d (by change D N≤2*D N;linarith only [d])
  have B0 : 0≤B N := by unfold B;positivity
  have l0 := log_nonneg geo.1
  have lp := l0.trans lg
  have upper : L N≤TiltedPrimeBand.L (D N) := log_le_log (mul_pos (by norm_num) d) (by
    change 2*D N≤8*D N
    linarith only [d])
  have poly' : 4096*(L N)^4≤ShortDescent.rate N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp upper 4) (by norm_num)).trans poly
  have a : 7*B N*log (D N)≤7*B N*L N :=
    mul_le_mul_of_nonneg_left lg (mul_nonneg (by norm_num) B0)
  have b : 7*B N*L N≤3584*(L N)^4 := calc
    _ = B N*(7*L N) := by ring
    _ ≤ (512*(L N)^3)*(7*L N) := mul_le_mul_of_nonneg_right bits (mul_nonneg (by norm_num) lp)
    _ = _ := by ring
  have c : 3584*(L N)^4≤4096*(L N)^4 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg lp 4)
  have all := a.trans (b.trans (c.trans poly'))
  change log C≤ShortDescent.rate N at big
  rw [←exp_log Cp,←exp_add,rpow_def_of_pos d,exp_le_exp]
  rw [show log (D N)*(-7*B N)= -(7*B N*log (D N)) by ring]
  have rr : 0≤ShortDescent.rate N := rpow_nonneg d.le _
  linarith only [all,big,rr]

private theorem pay : ∀ᶠ N : ℕ in atTop,
    64*(K N+1)*exp (-(70*ShortDescent.rate N))≤(D N)^(-7*B N) := by
  filter_upwards [stretched 192 (by norm_num),
    Dtop.eventually (TiltedLimits.logBudget 193 (by norm_num : (0:ℝ)<13/100)),geometry]
    with N rate lg geo
  have dp := zero_lt_one.trans_le geo.1
  have aa : (D N)^(193:ℝ)≤exp (ShortDescent.rate N) := by
    rw [rpow_def_of_pos dp,exp_le_exp]
    change 193*log (D N)≤ShortDescent.rate N at lg
    linarith only [lg]
  have a1 : 1≤exp (ShortDescent.rate N) := one_le_exp (rpow_nonneg dp.le _)
  have m : 64*(K N+1)≤192*exp (ShortDescent.rate N) := by
    unfold K
    linarith only [aa,a1]
  exact (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans (by
    rw [mul_assoc,←exp_add,show ShortDescent.rate N+ -(70*ShortDescent.rate N)= -(69*ShortDescent.rate N) by ring]
    exact rate)

theorem conditional (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,∀G : Polynomial (ZMod 2),∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,admissible q.val Q r t →
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (A.form Q r) t
    let σ := ShortScorePhysicalWidth.sigma N
    let P := lowEdge s
    0<finiteMass N.size σ E ∧ (q.val:ℝ)*finiteMass N.size σ E≤3 ∧
      finiteMean N.size σ E (fun x=>fail (siteSum N q.val P Q r t) (proxySum N q.val P Q r t (A.form Q r) x))≤
      (D N)^(-7*B N) := by
  filter_upwards [NativeMainTopProxySites.physical rh,pay,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.geometry] with N physical pay coeff geo
  intro j s n top band deg q G A Q hQ r hr t ht E σ P
  obtain ⟨ep,up,sites⟩ := physical j s n top band deg q G A Q hQ r hr t ht
  let exc := exp (-(70*ShortDescent.rate N))
  let S := points N q.val P Q r t
  let f := A.form Q r
  let d := pointDensity N q.val Q r
  let U := pointProxy N q.val Q r f
  let B := pointBad N q.val Q r f
  have h0 : 0≤K N+1 := add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) zero_le_one
  have j0 : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have I0 (v : ℕ×ℕ) (_hv : v∈S) (x : Fin (n+2)→ℤ) : 0≤B v x := by
    dsimp only [B,pointBad,FifthOwnProxyLaw.exceptional,PhysicalScalarException.test]
    split <;> norm_num
  have b := fibre E j0 coeff.2.2.1 ep S d U B (K N+1) exc h0 (exp_pos _).le
    (fun v hv=>(sites v hv).1) (fun v hv=>(sites v hv).2.1) I0 (fun v hv x=>(sites v hv).2.2 x)
  exact ⟨ep,up,b.trans pay⟩

theorem original (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,∀G : Polynomial (ZMod 2),∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    @FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp)
      (n+2) q.val ⟨(incomingData q).1.ne_zero⟩ (M N) A.form
      (fun Q r (t : ZMod q.val) xs=>fail (siteSum N q.val (lowEdge s) Q r t)
        (proxySum N q.val (lowEdge s) Q r t (A.form Q r) (PhysicalFiniteSampler.decode (n+2) xs)))≤
      3*(D N)^(-7*B N) := by
  filter_upwards [conditional rh,FifthIncomingPooledBudget.parentDenominatorLower rh,
    IntegerInputScales.geometry] with N cond pop geo
  intro j s n top band deg q G A large sp
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let f := A.form
  let σ := ShortScorePhysicalWidth.sigma N
  let E := fun Q r (t : ZMod q.val)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let F := fun Q r (t : ZMod q.val) (x : Fin (n+2)→ℤ)=>
    fail (siteSum N q.val (lowEdge s) Q r t) (proxySum N q.val (lowEdge s) Q r t (f Q r) x)
  let η := (D N)^(-7*B N)
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have localAt (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (t : ZMod q.val) (ht : admissible q.val Q r t) := cond j s n top band deg q G A Q hQ r hr t ht
  change FifthIncomingPublic.markedMean _ _ f (fun Q r t xs=>F Q r t (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [OriginalMainCountAtPrintedStep.publicTape large sp f F,
    ←OriginalMainLocalCount.sameTape E F (fun Q hQ r hr t ht=>(localAt Q hQ r hr t ht).1)]
  have dom := FifthChildRationalGrid.markedMono q.val (M N) _ (fun _ _ _=>3*η)
    (fun Q hQ r hr t ht=>by
      have h := localAt Q hQ r hr t ht
      change ((q.val:ℝ)*finiteMass N.size σ (E Q r t))*finiteMean N.size σ (E Q r t) (F Q r t)≤_
      have pay := mul_le_mul h.2.2 h.2.1 (mul_nonneg (Nat.cast_nonneg _) h.1.le) η0
      rw [mul_comm ((q.val:ℝ)*finiteMass N.size σ (E Q r t))]
      exact pay.trans_eq (mul_comm η 3))
  exact dom.trans (FifthChildRationalGrid.markedConst q.val (M N) pop.2.2.1 (mul_nonneg (by norm_num) η0))

end NativeMainTopIncomingProxy
