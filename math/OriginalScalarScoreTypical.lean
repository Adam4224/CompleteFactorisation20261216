module

public import OriginalMainProxyMoment
public import OnePointAtInput

@[expose] public section

/-! Astra 6.2. Small scores centre the actual clipped unit-cell statistic
at the uncorrected reference, with a power-saving relative error. -/
noncomputable section
namespace OriginalScalarScoreTypical

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale scaleTop workScale)
open SignedPhysicalScore PhysicalPointTest ScaleUnitSieve RoundedScoreCutoffs
open PositiveRetainedRectangle SignedCellTransport ScheduledSignedWindow
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def delta (N : ℕ) : ℝ := (D N)^(-(1/4:ℝ))/16

def smallScore (N : ℕ) : ℕ := down ((L N)^16)

theorem absorbed (C : ℝ) (c0 : 0≤C) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop,C*(L N)^j/rootScale N≤delta N := by
  filter_upwards [ShortDescent.logarithmBudget (16*C) (by positivity) j (by norm_num : (0:ℝ)<1/12),geometry]
    with N pay geo
  have dp := zero_lt_one.trans_le geo.1
  have ap : 0<rootScale N := rpow_pos_of_pos dp _
  apply (div_le_iff₀ ap).mpr
  change C*(L N)^j≤((D N)^(-(1/4:ℝ))/16)*(D N)^(1/3:ℝ)
  rw [div_mul_eq_mul_div,←rpow_add dp,show -(1/4:ℝ)+1/3=1/12 by norm_num]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by linarith only [pay])

theorem cutoff : ∀ᶠ N : ℕ in atTop,0<smallScore N ∧ smallScore N≤IntegerPhaseDenominator.U N 2 := by
  filter_upwards [SmallScoreAtInput.printed,IntegerInputScales.schedule 2,geometry]
    with N small sc geo
  let z := IntegerPhaseDenominator.z N
  let a := IntegerPhaseDenominator.a N
  have hp : 0<H N := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _)
    (zero_lt_one.trans_le geo.2.1)
  have az : 0≤a := mul_nonneg (by have b := sc.2.2.2.2.1;linarith only [b]) (log_nonneg geo.1)
  have zp : 0<z := small.1
  have z1 : (1:ℝ)≤z := Nat.one_le_cast.mpr zp
  have q : 1≤log (2*(z:ℝ)) := by
    have t : 1/log (2*(z:ℝ))≤1/2 := small.2.2.2.1
    have qp : 0<log (2*(z:ℝ)) := log_pos (by linarith only [z1])
    have b := (div_le_iff₀ qp).mp t
    linarith only [b]
  have Hhi := sc.2.2.2.2.2.2.1
  have hg : H N≤highLog 2 (H N) a z := by
    unfold highLog
    have r : H N≤(2*(2:ℝ)+20)*(H N+a/8) := by linarith only [hp,az]
    exact r.trans (le_mul_of_one_le_right (hp.le.trans r) q)
  obtain ⟨u0,lb,_⟩ := ceilLog ((pow_nonneg (show 0≤L N by linarith only [sc.2.1]) 16).trans (Hhi.trans hg))
  have v0 : 0<smallScore N := small.2.1
  have vl : log (smallScore N:ℝ)≤(L N)^16 := small.2.2.2.2.2.2.1
  exact ⟨v0,Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr v0)
    (Nat.cast_pos.mpr u0)).mp (vl.trans (Hhi.trans (hg.trans lb))))⟩

theorem minClose {a b d E : ℝ} (db : d≤b) (ha : |a-d|≤E) :
    |min a b-d|≤E := by
  by_cases h : a≤b
  · simpa only [min_eq_left h] using ha
  · rw [min_eq_right (le_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr db)]
    exact ((sub_le_sub_right (le_of_not_ge h) d).trans (le_abs_self _)).trans ha

theorem cell (rh : RiemannHypothesis) (A J : ℝ) (A0 : 0≤A) :
    ∃T : ℝ,0<T ∧ ∀ᶠ N : ℕ in atTop,∀ (u Y V : ℝ) (P₀ k h K e : ℕ)
      (w : Window k) (c : Cell w h K e),
      0<k → 0<h → 8≤u → rootScale N≤10*u →
      Parameters c N u Y A J V 2 1 T P₀ →
      ∀s : ℕ,s∣DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h → s≤smallScore N →
      let d := ref c.ask c.x h
      |PhysicalSignedPhase.proxy (test c.ask) c.x w.len h (IntegerPhaseDenominator.z N)
        (IntegerPhaseDenominator.U N 2) (correctedRef c.ask h c.x) s-d|≤delta N*d := by
  obtain ⟨T,Tp,source⟩ := SignedPhysicalScore.fromRH rh
  obtain ⟨C,j,Cp,pays⟩ := SignedScoreRate.coefficient
  obtain ⟨lo,good⟩ := eventually_atTop.mp (pays.and (CorrectedBandScale.reference A A0))
  refine ⟨T,Tp,?_⟩
  filter_upwards [IntegerPhaseDenominator.actual 2 (by norm_num),cutoff,SmallScoreAtInput.printed,
    absorbed (640*(30*A+10)) (by positivity) 16,absorbed (640*C) (by positivity) j,
    scaleTop.eventually_ge_atTop (10*max lo 8),geometry,IntegerInputScales.schedule 2] with
    N denominator cutoff small shapeBudget errorBudget large geo sched
  intro u Y V P₀ k h K e w c kp hp u8 fit p s sq actual d
  let z := IntegerPhaseDenominator.z N
  let U := IntegerPhaseDenominator.U N 2
  let ν := IntegerPhaseDenominator.ν N
  let ko := IntegerPhaseDenominator.ko N Y
  let δ := delta N
  let b := δ/64
  let o := c.ask
  let M := fun t => SaddleFormula.shape (FixedContentBand.dens e c.x t) (FixedContentBand.beta e c.x t)
    h (2^e) (DeterminantExceptions.modulus z h) s
  have δ0 : 0<δ := div_pos (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _) (by norm_num)
  have δ1 : δ≤1 := div_le_iff₀ (by norm_num : (0:ℝ)<16) |>.mpr (by
    have r := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
    linarith only [r])
  have b16 : b≤1/16 := by dsimp only [b];linarith only [δ1]
  have up : 0<u := by linarith only [u8]
  have u66 : lo≤u := by linarith only [fit,large,le_max_left lo (8:ℝ)]
  have aP : 0<rootScale N := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have L1 : 1≤L N := by linarith only [sched.2.1]
  have ly : 0≤(L N)^16 := pow_nonneg (zero_le_one.trans L1) _
  have ly1 : 1≤(L N)^16 := one_le_pow₀ (n := _) L1
  have ls : log (s:ℝ)≤(L N)^16 := by
    have sp := Nat.pos_of_dvd_of_pos sq (DeterminantExceptions.modulusPos z h)
    exact (log_le_log (Nat.cast_pos.mpr sp) (Nat.cast_le.mpr actual)).trans small.2.2.2.2.2.2.1
  have lz : log (z:ℝ)≤(L N)^16 := small.2.2.2.2.2.1
  have Su : s≤U := actual.trans cutoff.2
  have ml : h≤w.period := c.step ▸ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left h (show 1≤k from kp))
  have lp := (Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide
  obtain ⟨zp,_,tp,th,ts,order,numOrder,edge,lowDen,_,_,_⟩ :=
    denominator Y u h w.period w.len hp ml lp u8 p.upperIndex p.logs p.logCutoff p.mesh
  have lm (t : ℕ) (_tj : t∈parents o h) : 0≤FixedContentBand.dens e c.x t :=
    div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have θ1 (t : ℕ) (tj : t∈parents o h) : FixedContentBand.beta e c.x t≤1 :=
    (p.parents t tj).2.2.2.2.1
  have θ0 (t : ℕ) (tj : t∈parents o h) : 3/4≤FixedContentBand.beta e c.x t := by
    -- The scalar shape only needs a lower saddle bound of three quarters.
    -- The same bound follows from its existing A/u control eventually.
    have m := (p.parents t tj).2.2.2.2.2
    have Aq : A/u≤1/4 := (div_le_iff₀ up).mpr (by
      have hm := (div_le_iff₀ aP).mp shapeBudget
      have x := mul_le_mul_of_nonneg_left ly1 (show 0≤640*(30*A+10) by positivity)
      have y := mul_le_mul_of_nonneg_right δ1 aP.le
      change 640*(30*A+10)*(L N)^16≤δ*rootScale N at hm
      linarith only [fit,hm,x,y,A0])
    linarith only [m,Aq]
  have errPay : C*(TiltedPrimeBand.L u)^j/u≤δ/64 := by
    have L0 : 0≤TiltedPrimeBand.L u := log_nonneg (by linarith only [u8] : 1≤8*u)
    have lu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ L0 p.logs j) Cp.le
    have a := (div_le_iff₀ aP).mp errorBudget
    have mul := mul_le_mul_of_nonneg_left fit (div_nonneg δ0.le (by norm_num : (0:ℝ)≤64))
    exact (div_le_iff₀ up).mpr (by
      change 640*C*(L N)^j≤δ*rootScale N at a
      linarith only [lu,a,mul])
  have b1 : 1/u≤b := (div_le_iff₀ up).mpr (by
    have a := (div_le_iff₀ aP).mp shapeBudget
    have x := mul_le_mul_of_nonneg_left ly1 (show 0≤640*(30*A+10) by positivity)
    have ch := mul_le_mul_of_nonneg_left fit (div_nonneg δ0.le (by norm_num : (0:ℝ)≤64))
    change 640*(30*A+10)*(L N)^16≤δ*rootScale N at a
    dsimp only [b]
    linarith only [x,a,ch,A0])
  have tilt (t : ℕ) (tj : t∈parents o h) :
      (1-FixedContentBand.beta e c.x t)*(log (s:ℝ)+log (z:ℝ)+4)≤b := by
    have s0 := log_natCast_nonneg s
    have z0 := log_natCast_nonneg z
    have bl := (p.parents t tj).2.2.2.2.2
    have budget := (div_le_iff₀ aP).mp shapeBudget
    change 640*(30*A+10)*(L N)^16≤δ*rootScale N at budget
    have a := mul_le_mul bl (show log (s:ℝ)+log (z:ℝ)+4≤6*(L N)^16 by linarith only [ls,lz,ly1])
      (by linarith only [s0,z0]) (div_nonneg A0 up.le)
    have q : A/u*(6*(L N)^16)≤b := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ up).mpr
      have ch := mul_le_mul_of_nonneg_left fit (div_nonneg δ0.le (by norm_num : (0:ℝ)≤64))
      dsimp only [b]
      nlinarith only [budget,ch,mul_nonneg A0 ly,mul_nonneg (show (0:ℝ)≤10 by norm_num) ly]
    exact a.trans q
  have approx (t : ℕ) (tj : t∈parents o h) :
      |M t-FixedContentBand.dens e c.x t|≤(δ/4)*FixedContentBand.dens e c.x t := by
    obtain r0|rp := (lm t tj).eq_or_lt
    · have zM : M t=0 := by
        dsimp only [M,SaddleFormula.shape,SaddleFormula.corrected]
        rw [←r0,zero_mul,zero_div,zero_mul,zero_mul,zero_div]
      rw [←r0,zM,sub_zero,abs_zero,mul_zero]
    · have v := ShortDescent.unitScoreShape hp zp p.inside (DeterminantExceptions.modulusPos z h)
        (DeterminantExceptions.modulusSmooth z h) sq rp (θ0 t tj) (θ1 t tj)
        (show 1≤u by linarith only [u8]) p.zSmall p.hbits b1 b16 (tilt t tj)
      change |M t/FixedContentBand.dens e c.x t-1|≤12*b at v
      rw [show M t/FixedContentBand.dens e c.x t-1=
        (M t-FixedContentBand.dens e c.x t)/FixedContentBand.dens e c.x t by field_simp [rp.ne']] at v
      rw [abs_div,abs_of_pos rp] at v
      exact ((div_le_iff₀ rp).mp v).trans (mul_le_mul_of_nonneg_right (by
        dsimp only [b];linarith only [δ0]) rp.le)
  have χcap (t : ℕ) (tj : t∈parents o h) : χ o h c.x w.len z ko ν U (tau z) 1 t≤δ/64 :=
    ((good u u66).1 e c.x h z ko ν U w.len o p.zSmall p.zLarge p.hbits order numOrder edge
      (fun q qj => ⟨(p.parents q qj).2.1,(p.parents q qj).2.2.1⟩) t tj
      (by have b := θ0 t tj;linarith only [b])).trans errPay
  have Ms (t : ℕ) (tj : t∈parents o h) : M t≤2*FixedContentBand.dens e c.x t := by
    have w := (abs_le.mp (approx t tj)).2
    have q := mul_le_mul_of_nonneg_right δ1 (lm t tj)
    linarith only [w,q,lm t tj]
  have cZ := source e c.x w.len z h U ko ν o (tau z) 1 p.size c.positive lp zp hp p.inside tp th ts lowDen
    (fun q qj => (p.parents q qj).1) s sq Su
  let D' := ContentProjection.mean (ContentProjection.cell c.x w.len h)
    (fun m => m.gcd (DeterminantExceptions.modulus z h)) (test o).read s
  have E1 : (∑t∈parents o h,χ o h c.x w.len z ko ν U (tau z) 1 t*(rate o t*M t))≤
      δ/32*ref o c.x h := by
    rw [OriginalMainProxyRadial.expansion,mul_sum]
    apply sum_le_sum
    intro t tj
    have v0 : 0≤M t := by
      dsimp only [M,SaddleFormula.shape]
      have Z := PhysicalScalarClipping.correctedNonneg (FixedContentBand.dens e c.x t)
        (FixedContentBand.beta e c.x t) h (2^e) (lm t tj) (by have b := θ0 t tj;linarith only [b])
      have q := (SaddleFormula.signedPos ((DeterminantExceptions.modulus z h)/s).primeFactors
        (fun _ hu => Nat.prime_of_mem_primeFactors hu) (by have b := θ0 t tj;linarith only [b])).le
      exact div_nonneg (mul_nonneg (mul_nonneg Z (rpow_nonneg (Nat.cast_nonneg _) _)) q)
        (PatternFrequency.densityPositive _ (fun _ hu => Nat.prime_of_mem_primeFactors hu)).le
    have w0 := weights o h t tj
    exact (mul_le_mul_of_nonneg_right (χcap t tj) (mul_nonneg w0 v0)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ms t tj) w0)
        (div_nonneg δ0.le (by norm_num))).trans_eq (by ring))
  have shifted := PhysicalScalarClipping.bandError (parents o h) (rate o) M (FixedContentBand.dens e c.x)
    (fun t => (δ/4)*FixedContentBand.dens e c.x t) (fun t tj => weights o h t tj) approx cZ
  have E2 : (∑t∈parents o h,rate o t*((δ/4)*FixedContentBand.dens e c.x t))=δ/4*ref o c.x h := by
    rw [OriginalMainProxyRadial.expansion,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have E3 : |D'-ref o c.x h|≤δ*ref o c.x h := by
    rw [←OriginalMainProxyRadial.expansion,E2] at shifted
    have d0 := refNonneg o c.x h
    exact shifted.trans ((add_le_add_left E1 _).trans (by nlinarith only [mul_nonneg δ0.le d0]))
  have clip := (good u u66).2 e c.x h p.z₀ o hp p.cutoff.1 p.cutoff.2.1 p.cutoff.2.2.1 p.cutoff.2.2.2 p.hbits
    (fun q qj => ⟨(p.parents q qj).2.2.2.1,θ1 q qj,(p.parents q qj).2.2.2.2.2⟩)
  change |PhysicalSignedPhase.proxy (test o) c.x w.len h z U (correctedRef o h c.x) s-ref o c.x h|≤_
  rw [PhysicalSignedPhase.proxy,if_pos Su]
  exact minClose clip E3

end OriginalScalarScoreTypical
#print axioms OriginalScalarScoreTypical.cell
