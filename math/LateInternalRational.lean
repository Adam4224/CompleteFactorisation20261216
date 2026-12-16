module

public import LateInternalGeometry

@[expose] public section

/-! Astra 6.2. The original rational population throughout the varying
main descent, with the actual width and the unmodified rational cutoff. -/
noncomputable section
namespace LateInternalRational

open Finset Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation FifthIncomingAllPrimes
open MainInternalRational (axis Window deleteOne denominators baseTop)
open NativeLateMainSchedule LateInternalGeometry
open FifthHighBoxes (E)
open scoped Classical BigOperators Topology
set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

theorem baseFits {k N e : ℕ} (lo : lower k N≤e) : lower k N≤widthBits k N e := by
  change NativeLateMainSchedule.baseBits k N≤e at lo
  change NativeLateMainSchedule.baseBits k N≤boxBits e (NativeLateMainSchedule.baseBits k N)
  unfold boxBits
  omega

theorem boxExcess {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,0<q → q≤2^e →
      (979/1000:ℝ)*H N≤2*log (width k N e:ℝ)-log (q:ℝ) := by
  filter_upwards [reserveReady late,timeTop.eventually_ge_atTop 0] with N ready h
  intro e q qp hi
  have qlog : log (q:ℝ)≤E e := by
    simpa only [E,Nat.cast_pow,Nat.cast_ofNat,log_pow] using
      log_le_log (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr hi)
  have wl := mul_le_mul_of_nonneg_right (widthRound e (lower k N)).1 (log_nonneg (by norm_num : 1≤(2:ℝ)))
  have B := ready.2.2.2.2.2.1
  have ep : 0≤E e := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  change _≤(widthBits k N e:ℝ)*log 2 at wl
  rw [widthLog]
  unfold E at *
  linarith only [qlog,wl,B,ep,h]

theorem windows {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀V : ℕ,32≤V → V≤width k N (topBits N) → Window N V := by
  filter_upwards [FifthActiveRational.topExists,arithmetic,mainRanges,geometry,IntegerInputScales.powers 1,
    scaleTop.eventually_ge_atTop (2200*(1100:ℝ)^4),timeTop.eventually_ge_atTop 1,NativeLateMainDenominator.width0 late]
    with N top ar main geo lx xbig h1 topWidth
  intro V v32 vtop
  obtain ⟨tag⟩ := top
  let m := M N
  let z := numeratorEnd m V
  let L := log (y N:ℝ)
  let x := rootScale N
  let u := axis N V
  have d := ar tag
  have m0 : 0<m := (by decide : 0<32).trans_le d.heightLarge
  have mR : 0<(m:ℝ) := Nat.cast_pos.mpr m0
  have mz : m≤z := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    (Nat.mul_le_mul_left m ((by decide : 8≤32).trans v32))
  have nz := m0.trans_le mz
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr nz
  have hl := zero_lt_one.trans_le h1
  have xp : 0<x := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have Llo : 1000*H N≤L := main.2.2.2.2.2.2.1
  have Lhi : L≤1100*H N := main.2.2.2.2.2.2.2
  have Lp := (mul_pos (by norm_num : (0:ℝ)<1000) hl).trans_le Llo
  have w : 0<workScale N := mul_pos xp hl
  have lower : workScale N≤log (z:ℝ) := main.2.2.2.2.1.trans (log_le_log mR (Nat.cast_le.mpr mz))
  have bound : z≤m*width k N (topBits N) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m vtop)
  have cv : 0<(width k N (topBits N):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have raised := log_le_log zp (Nat.cast_le.mpr bound)
  rw [Nat.cast_mul,log_mul mR.ne' cv.ne'] at raised
  have upper : log (z:ℝ)≤2*workScale N := by
    linarith only [raised,main.2.2.2.2.2.1,topWidth,w]
  have ax : u*L=log (z:ℝ) := div_mul_cancel₀ _ Lp.ne'
  have uq : 0<u := div_pos (w.trans_le lower) Lp
  have lo : x≤1100*u := by
    apply (mul_le_mul_iff_left₀ hl).mp
    change x*H N≤1100*u*H N
    have h := mul_le_mul_of_nonneg_left Lhi uq.le
    change x*H N≤log (z:ℝ) at lower
    nlinarith only [h,lower,ax]
  have hi : 500*u≤x := by
    apply (mul_le_mul_iff_left₀ hl).mp
    change 500*u*H N≤x*H N
    have h := mul_le_mul_of_nonneg_left Llo uq.le
    change log (z:ℝ)≤2*(x*H N) at upper
    nlinarith only [h,upper,ax]
  have us : u≤L := by
    have h := le_mul_of_one_le_right xp.le geo.2.1
    change x≤H N at h
    linarith only [h,hi,Llo,uq,hl]
  have L4 : L≤u^4 := by
    rw [pow_one] at lx
    change IntegerInputScales.L N≤x at lx
    have lam : lam N≤2*x := by linarith only [geo.2.2.1,lx]
    have h := mul_le_mul_of_nonneg_left lam xp.le
    change H N≤x*(2*x) at h
    have p := pow_le_pow_left₀ xp.le lo 4
    have big : 1≤x := by linarith only [xbig]
    have sq : (2200:ℝ)*1100^4≤x^2 := xbig.trans (by nlinarith only [big,sq_nonneg (x-1)])
    have b := mul_le_mul_of_nonneg_right sq (sq_nonneg x)
    nlinarith only [h,p,b,Lhi]
  exact ⟨nz,d.cutoffBits,lo,hi,us,L4,(exp_log zp).symm.trans (congrArg exp ax.symm)⟩

theorem smoothNumerators {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀V : ℕ,32≤V → V≤width k N (topBits N) →
    let z := numeratorEnd (M N) V
    (z:ℝ)*exp (-(3*H N/500))/8≤(nums (y N) (M N) V 1).card := by
  obtain ⟨a,density⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  obtain ⟨b,interval⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [windows late,geometry,lamTop.eventually_ge_atTop 530,
    scaleTop.eventually_ge_atTop (max 4400 (max (1100*a) (1100*b))),workTop.eventually_ge_atTop 8] with N win geo lamBig top w8
  intro V v32 vmax z
  let u := axis N V
  let y := FifthIncomingNormalization.y N
  let x := rootScale N
  have w := win V v32 vmax
  have lo : x≤1100*u := w.lower
  have hi : 500*u≤x := w.upper
  have x0 : 0<x := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have big : 4400≤x := (le_max_left _ _).trans top
  have a0 : a≤u := by linarith only [lo,((le_max_left _ _).trans ((le_max_right _ _).trans top) : 1100*a≤x)]
  have b0 : b≤u := by linarith only [lo,((le_max_right _ _).trans ((le_max_right _ _).trans top) : 1100*b≤x)]
  have up : 0<u := by linarith only [big,lo]
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr w.positive
  let P := SmoothRatios.Ψ y z
  have Pp : 0<P := SmoothRatios.positive (by exact_mod_cast w.positive)
  have ell : 0<TiltedPrimeBand.L u := log_pos (by change (1:ℝ)<8*u;linarith only [big,lo])
  have ul : 8*u≤log (N:ℝ) := by
    rw [←rootIdentity geo.1 geo.2.1]
    have h := mul_le_mul_of_nonneg_left w8 x0.le
    change x*8≤rootScale N*workScale N at h
    linarith only [h,hi,up]
  have l : TiltedPrimeBand.L u≤lam N := log_le_log (by positivity : (0:ℝ)<8*u) ul
  have zlog := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have slog : log (TiltedPrimeBand.L u)≤lam N := by linarith only [l,log_le_sub_one_of_pos ell]
  have ds := density u a0 (rationalBits N) w.bits w.rangeLow w.rangeHigh
  change |log (SmoothRatios.Ψ y (exp (u*log (y:ℝ)))/exp (u*log (y:ℝ)))+u*log u|≤u*(530+log (TiltedPrimeBand.L u)) at ds
  have eid : (z:ℝ)=exp (u*log (y:ℝ)) := w.identity
  rw [←eid] at ds
  have price := mul_le_mul_of_nonneg_right hi (zero_le_one.trans geo.2.1)
  change 500*u*lam N≤H N at price
  have logr : -(3*H N/500)≤log (P/(z:ℝ)) := by
    have p := mul_le_mul_of_nonneg_left zlog up.le
    have q := mul_le_mul_of_nonneg_left slog up.le
    have t := mul_le_mul_of_nonneg_left lamBig up.le
    change |log (P/(z:ℝ))+u*log u|≤_ at ds
    linarith only [(abs_le.mp ds).1,p,q,t,price]
  have pz := exp_le_exp.mpr logr
  rw [exp_log (div_pos Pp zp)] at pz
  have vol : (z:ℝ)*exp (-(3*H N/500))≤P := (mul_comm _ _).le.trans ((le_div_iff₀ zp).mp pz)
  have eq : tops (M N) V 1=z := by simp [z,numeratorEnd,tops]
  have cut := (interval u b0 (rationalBits N) (M N) V 1 w.bits w.rangeLow w.rangeHigh (eq ▸ eid)).1
  rw [eq] at cut
  exact (div_le_div_of_nonneg_right vol (by norm_num : (0:ℝ)≤8)).trans cut


theorem afterDeletion {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀V q : ℕ,32≤V → V≤width k N (topBits N) →
    q.Prime → 2^FifthWindowCase.baseBits N≤q →
    ((nums (y N) (M N) V 1).card:ℝ)/2≤(childNumerators q (y N) (M N) V).card ∧
    (numeratorEnd (M N) V:ℝ)*exp (-(3*H N/500))/16≤(childNumerators q (y N) (M N) V).card := by
  filter_upwards [smoothNumerators late rh,baseLog,timeTop.eventually_ge_atTop 64] with N supply base big
  intro V q v32 vmax qp qlo
  let z := numeratorEnd (M N) V
  let A : ℝ := (nums (y N) (M N) V 1).card
  let K : ℝ := (childNumerators q (y N) (M N) V).card
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have base0 : 0<((2^FifthWindowCase.baseBits N:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qL := base.trans (log_le_log base0 (Nat.cast_le.mpr qlo))
  have qBig : 16*exp (3*H N/500)≤(q:ℝ) :=
    (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) q0).mp (by
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
      linarith only [qL,big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)])
  have drop : (z/q:ℕ)≤(z:ℝ)*exp (-(3*H N/500))/16 := calc
    ((z/q:ℕ):ℝ) ≤ (z:ℝ)/q := Nat.cast_div_le
    _ ≤ (z:ℝ)/(16*exp (3*H N/500)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (exp_pos _)) qBig
    _ = _ := by rw [exp_neg];ring
  have cut := deleteOne q (y N) (M N) V qp
  have del : A≤K+((z/q:ℕ):ℝ) := by dsimp only [A,K,z];exact_mod_cast cut
  have cnt := supply V v32 vmax
  change (z:ℝ)*exp (-(3*H N/500))/8≤A at cnt
  constructor <;> change _≤K <;> linarith only [del,drop,cnt]


theorem logWidth {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀V : ℕ,32≤V → V≤width k N (topBits N) →
    4096*log (V:ℝ)≤exp ((3/1000:ℝ)*H N) := by
  filter_upwards [geometry,NativeLateMainDenominator.width0 late,scaleTop.eventually_ge_atTop 2000000,lamTop.eventually_ge_atTop 1,
    timeTop.eventually_ge_atTop 1] with N g child scale lamOne h1
  intro V v32 hi
  have v1 : 1<(V:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have vp := zero_lt_one.trans v1
  have l := (log_le_log vp (Nat.cast_le.mpr hi)).trans child
  have x1 : 1≤rootScale N := by linarith only [scale]
  have w0 : 0≤workScale N := mul_nonneg (zero_le_one.trans x1) (zero_le_one.trans h1)
  have wn := (le_mul_of_one_le_left w0 x1).trans_eq (rootIdentity g.1 g.2.1)
  have cap : log (V:ℝ)≤log (N:ℝ) := by linarith only [l,wn,w0]
  have ll : log (log (V:ℝ))≤lam N := log_le_log (log_pos v1) cap
  have hlarge : 2000000*lam N≤H N := mul_le_mul_of_nonneg_right scale (zero_le_one.trans lamOne)
  apply (log_le_log_iff (mul_pos (by norm_num) (log_pos v1)) (exp_pos _)).mp
  rw [log_mul (by norm_num) (log_pos v1).ne',log_exp]
  linarith only [ll,hlarge,lamOne,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4096)]

theorem referenceFloor {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    lower k N≤e → e≤upper k N → q.Prime → 2^lower k N≤q → q≤2^e →
    exp ((97/100:ℝ)*H N)≤childReference q (y N) (M N) (width k N e) := by
  filter_upwards [afterDeletion late rh,denominators rh,boxExcess late,logWidth late,baseTop.eventually_ge_atTop 32,reserveReady late,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N num den excess logs bot ready mBig
  intro e q lo hi qp qlo qhi
  let v := width k N e
  let m := M N
  let z := numeratorEnd m v
  have mono := NativeLateMainIncoming.baseMonotone late N
  have vlow : 2^FifthWindowCase.baseBits N≤v := (Nat.pow_le_pow_right (by decide) mono).trans
    (Nat.pow_le_pow_right (by decide) (baseFits lo))
  have vup : v≤width k N (topBits N) := widthMonotone k N (hi.trans ready.2.2.2.2.1)
  have v32 : 32≤v := bot.trans vlow
  have v1 : 1<(v:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have vp := zero_lt_one.trans v1
  have vl := log_pos v1
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le mBig.1)
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have qm := mul_pos q0 mp
  have minX : (m:ℝ)*v/16≤(z:ℝ) := by
    have mv : 16≤m*v := (by decide : 16≤32).trans (mBig.1.trans (Nat.le_mul_of_pos_right _ ((by decide : 0<32).trans_le v32)))
    have t : m*v≤16*z := by dsimp only [z,numeratorEnd];omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by simpa only [mul_comm (z:ℝ) 16] using (by exact_mod_cast t : (m:ℝ)*v≤16*(z:ℝ)))
  have smooth := (num v q v32 vup qp ((Nat.pow_le_pow_right (by decide) mono).trans qlo)).2
  have counts := den v q vlow qp
  let δ := exp (-(3*H N/500))
  have δp : 0<δ := exp_pos _
  have hlow : ((m:ℝ)*v/16)*δ/16≤(childNumerators q (y N) m v).card :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right minX δp.le) (by norm_num)).trans smooth
  have b := mul_le_mul hlow counts (div_nonneg vp.le (mul_nonneg (by norm_num) vl.le)) (Nat.cast_nonneg _)
  have lower : (v:ℝ)^2/(q:ℝ)*δ/(4096*log (v:ℝ))≤childReference q (y N) m v := by
    apply le_trans _ (div_le_div_of_nonneg_right b qm.le)
    apply le_of_eq
    field_simp [q0.ne',mp.ne',vl.ne']
    ring
  have vpow : exp ((979/1000:ℝ)*H N)≤(v:ℝ)^2/q := by
    apply (le_log_iff_exp_le (div_pos (sq_pos_of_pos vp) q0)).mp
    rw [log_div (sq_pos_of_pos vp).ne' q0.ne',log_pow,Nat.cast_ofNat]
    exact excess e q qp.pos qhi
  apply le_trans _ lower
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4096) vl)).mpr
  have p := mul_le_mul_of_nonneg_left (logs v v32 vup) (exp_pos ((97/100:ℝ)*H N)).le
  apply p.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right vpow δp.le)
  dsimp only [δ]
  rw [←exp_add,←exp_add]
  apply exp_le_exp.mpr
  linarith


end LateInternalRational
#print axioms LateInternalRational.referenceFloor
