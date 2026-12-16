module

public import Batteries.Tactic.OpenPrivate
public import BitEpochCostRates
public import PrintedScheduleCoefficient
public import LateMainSourceGateCost
public import MainPrivateEntropyLimit
public import ReachedFastGateDraft
import all LateInternalGatePrices
import all LateMainSourceGateCost

@[expose] public section

/-! Astra 6.2. The actual visit counter and the numerical scan range must
be multiplied separately at each of the five private screens. -/
noncomputable section
namespace BitScreenPrice
open Filter Real IntegerInputScales FifthHighBoxes
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop scaleTop)
open MainPrivateEntropyLimit (topRate tagCutoff)
open GuardedCantorRecognition (cutoffBits cutoffBitsExact)
open LateAuxiliarySchedule (base reserve epsilon du)
open private logWork from LateMainSourceGateCost
open private ellipticLog genusLog from LateInternalGatePrices
open scoped Topology BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000

abbrev target (N : ℕ) (i : Fin 5) := MainPrivateScreenReports.cutoff N i
def fraction (i : Fin 5) : ℝ := ((i.val:ℝ)+1)/6
def windowRate (i : Fin 5) : ℝ := ((i.val:ℝ)+1)*(1607/10000)

private theorem fraction_pos (i : Fin 5) : 0<fraction i := by
  unfold fraction
  positivity

private theorem tag_size (i : Fin 5) :
    Tendsto (fun N : ℕ => ((target N i).size:ℝ)/workScale N) atTop
      (𝓝 (MainRoutedSchedule.xfrac i*topRate)) := by
  have tiny := workTop.inv_tendsto_atTop
  have lim := (tagCutoff i).add tiny
  rw [add_zero] at lim
  apply lim.congr
  intro N
  simp only [target,MainPrivateScreenReports.cutoff,Nat.size_pow,Nat.cast_add,Nat.cast_one,
    add_div,one_div,Pi.inv_apply]

private theorem tag_constant (i : Fin 5) : 0<MainRoutedSchedule.xfrac i*topRate := by
  unfold MainRoutedSchedule.xfrac topRate
  positivity

private theorem tag_size_top (i : Fin 5) : Tendsto (fun N : ℕ => (target N i).size) atTop atTop := by
  let χ := (MainRoutedSchedule.xfrac i*topRate)/2
  have cp : 0<χ := half_pos (tag_constant i)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tag_size i).eventually (lt_mem_nhds (show χ<MainRoutedSchedule.xfrac i*topRate by
    dsimp only [χ]; linarith only [tag_constant i])),
    workTop.eventually_ge_atTop ((b:ℝ)/χ),workTop.eventually_gt_atTop 0] with N rate room wp
  have lower := ((div_le_iff₀ cp).mp room).trans_eq (mul_comm _ _)
  exact_mod_cast lower.trans ((lt_div_iff₀ wp).mp rate).le

private theorem log_work_scale :
    Tendsto (fun N : ℕ => log (workScale N)/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have small := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lamTop
  have h := (tendsto_const_nhds (x := (2/3:ℝ))).add (small.const_mul (1/3:ℝ))
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [geometry,eventually_gt_atTop (1:ℕ)] with N g n
  have lp : 0<lam N := zero_lt_one.trans_le g.2.1
  rw [logWork (zero_lt_one.trans_le g.1) lp n,add_div,mul_div_assoc,mul_div_assoc,div_self lp.ne',mul_one]
  rfl

private theorem tag_log_size (i : Fin 5) :
    Tendsto (fun N : ℕ => log ((target N i).size:ℝ)/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have ratio := (continuousAt_log (tag_constant i).ne').tendsto.comp (tag_size i)
  have tiny := ratio.mul lamTop.inv_tendsto_atTop
  rw [mul_zero] at tiny
  have h := tiny.add log_work_scale
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [workTop.eventually_gt_atTop 0] with N wp
  have sp : 0<((target N i).size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr (Nat.pow_pos (by decide : 0<2)))
  change log (((target N i).size:ℝ)/workScale N)*(lam N)⁻¹+log (workScale N)/lam N=_
  rw [log_div sp.ne' wp.ne']
  change (log ((target N i).size:ℝ)-log (workScale N))*(lam N)⁻¹+log (workScale N)/lam N=_
  ring

private theorem tag_second_size (i : Fin 5) :
    Tendsto (fun N : ℕ => ((target N i).size.size:ℝ)*log 2/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have h := (InputDegreeScale.firstBits.comp (tag_size_top i)).mul (tag_log_size i)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [(tag_size_top i).eventually_gt_atTop 1,lamTop.eventually_gt_atTop 0] with N large lp
  have nz : log ((target N i).size:ℝ)≠0 := (log_pos (Nat.one_lt_cast.mpr large)).ne'
  change (_/log ((target N i).size:ℝ))*(log ((target N i).size:ℝ)/lam N)=_
  field_simp [nz,lp.ne']

private def rootBudget (N : ℕ) (i : Fin 5) : ℝ :=
  sqrt (((target N i).size:ℝ)*((target N i).size.size:ℝ))*log 2

private theorem tag_root (i : Fin 5) :
    Tendsto (fun N : ℕ => rootBudget N i/H N) atTop (𝓝 (fraction i*sqrt (500/1077:ℝ))) := by
  have first := (tag_size i).mul_const (log 2)
  have coeff : MainRoutedSchedule.xfrac i*topRate*log 2=(fraction i)^2*(250/359:ℝ) := by
    unfold MainRoutedSchedule.xfrac topRate fraction
    push_cast
    field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne'] <;> ring
  rw [coeff] at first
  have h := (first.mul (tag_second_size i)).sqrt
  rw [show (fraction i)^2*(250/359:ℝ)*(2/3)=(fraction i)^2*(500/1077:ℝ) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (fraction_pos i).le] at h
  apply h.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
  have id : workScale N*lam N=(H N)^2 := by
    change (rootScale N*(rootScale N*lam N))*lam N=(rootScale N*lam N)^2
    ring
  have l2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  change sqrt (((((target N i).size:ℝ)/workScale N)*log 2)*
    (((target N i).size.size:ℝ)*log 2/lam N))=rootBudget N i/H N
  rw [div_mul_eq_mul_div,div_mul_div_comm,id,sqrt_div (by positivity),sqrt_sq hp.le]
  unfold rootBudget
  rw [show ((target N i).size:ℝ)*log 2*(((target N i).size.size:ℝ)*log 2)=
    (((target N i).size:ℝ)*((target N i).size.size:ℝ))*(log 2)^2 by ring,
    sqrt_mul (by positivity),sqrt_sq l2]

theorem cutoff_rate (i : Fin 5) :
    Tendsto (fun N : ℕ => E (cutoffBits (target N i))/H N) atTop
      (𝓝 (fraction i*sqrt (500/1077:ℝ))) := by
  have rounding : Tendsto (fun N => log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have upper := (tag_root i).add rounding
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tag_root i) upper
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    unfold rootBudget E
    rw [cutoffBitsExact,Nat.cast_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (log_nonneg (by norm_num))) hp.le
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    unfold rootBudget E
    rw [cutoffBitsExact,Nat.cast_mul,←add_div,←add_one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (sqrt_nonneg _)).le
      (log_nonneg (by norm_num))) hp.le

theorem fast_bound (i : Fin 5) : ∀ᶠ N : ℕ in atTop,
    (LateInternalGatePrices.elliptic (target N i):ℝ)≤exp (windowRate i*H N) := by
  have root : sqrt (500/1077:ℝ)<6814/10000 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have slack := mul_lt_mul_of_pos_left root (fraction_pos i)
  filter_upwards [(cutoff_rate i).eventually (gt_mem_nhds slack),timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (2000000*log 2)] with N rate hp rounding
  have upper := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mp rate).le (by norm_num : (0:ℝ)≤1415/1000)
  apply (log_le_log_iff (by unfold LateInternalGatePrices.elliptic; positivity) (exp_pos _)).mp
  rw [log_exp]
  have nonneg := mul_nonneg (Nat.cast_nonneg i.val : (0:ℝ)≤(i.val:ℝ)) hp.le
  unfold windowRate fraction at *
  nlinarith only [ellipticLog (target N i),upper,rounding,nonneg,hp.le]

private theorem cutoff_mono {a b : ℕ} (le : a≤b) : cutoffBits a≤cutoffBits b := by
  have size := Nat.size_le_size le
  have bits := Nat.size_le_size size
  rw [cutoffBitsExact,cutoffBitsExact]
  exact Nat.ceil_mono (sqrt_le_sqrt (Nat.cast_le.mpr (Nat.mul_le_mul size bits)))

theorem base_bound {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ i : Fin 5,
    (LateInternalGatePrices.genus (LatePrivateCutoffs.baseCutoff k N i):ℝ)≤exp (windowRate i*H N) := by
  let q := LatePrivateCutoffs.baseQ k
  have qp : 0<(q:ℝ) := by
    change 0<(LatePrivateCutoffs.baseQ k:ℝ)
    rw [LatePrivateCutoffs.baseValue]
    exact (by norm_num : (0:ℝ)<95/100).trans_le (LateAuxiliarySchedule.baseRange (by omega : 12≤k)).1
  obtain ⟨v,vp,small⟩ := LateInternalCutoffCost.negligible (by norm_num : (0:ℝ)<1/100)
  filter_upwards [small,BitEpochCostRates.clock_le_input q qp,
    (LatePrivateCutoffs.units_limit qp).eventually (gt_mem_nhds (show (q:ℝ)<(q:ℝ)+1 by linarith)),
    scaleTop.eventually_ge_atTop (((q:ℝ)+1)/v),timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (100*log 2)] with N small fit ratio root hp rounding
  let e : ℕ := ⌈q*(FifthWindowCase.timeBits N:ℚ)/(83/100)⌉₊
  have fit' : e+1≤N.size := by
    have size := Nat.size_le_size fit
    change (2^e:ℕ).size≤N.size at size
    simpa only [Nat.size_pow] using size
  have price := ((div_lt_iff₀ hp).mp ratio).le
  change log ((2^e:ℕ):ℝ)≤((q:ℝ)+1)*H N at price
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at price
  have budget : E e≤v*workScale N := by
    change (e:ℝ)*log 2≤v*(rootScale N*H N)
    exact price.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ vp).mp root) hp.le).trans_eq (by ring))
  have baseLimit := small e fit' budget
  intro i
  have le : LatePrivateCutoffs.baseCutoff k N i≤2^e := min_le_left _ _
  have mono := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cutoff_mono le)) (log_nonneg (by norm_num : (1:ℝ)≤2))
  have cut : E (cutoffBits (LatePrivateCutoffs.baseCutoff k N i))≤(1/100:ℝ)*H N := mono.trans baseLimit
  have used := mul_le_mul_of_nonneg_left cut (by norm_num : (0:ℝ)≤2001/1000)
  apply (log_le_log_iff (by unfold LateInternalGatePrices.genus; positivity) (exp_pos _)).mp
  rw [log_exp]
  have nonneg := mul_nonneg (Nat.cast_nonneg i.val : (0:ℝ)≤(i.val:ℝ)) hp.le
  unfold windowRate
  nlinarith only [genusLog (LatePrivateCutoffs.baseCutoff k N i),used,rounding,nonneg,hp.le]

def visitRate (k : ℕ) (i : Fin 5) : ℝ :=
  base k+reserve k/2+(5-(i.val:ℝ))*(1077/6875)+1/10000

theorem visits_bound {k : ℕ} (late : 15≤k) (i : Fin 5) : ∀ᶠ N : ℕ in atTop,∀ columns : ℕ,
    (((LatePrivateCutoffs.caps k N columns).visits i):ℝ)≤exp (visitRate k i*H N) := by
  let j : Fin 6 := ⟨i.val,by omega⟩
  have room : base k+reserve k/2+(5-(j.val:ℝ))*(1077/6875)<visitRate k i := by
    change base k+reserve k/2+(5-(i.val:ℝ))*(1077/6875)<_
    unfold visitRate
    linarith
  filter_upwards [(LatePrivateCutoffs.counter_limit late j).eventually (gt_mem_nhds room),
    timeTop.eventually_gt_atTop 0] with N below hp
  intro _columns
  change (LatePrivateCutoffs.counter k N j:ℝ)≤_
  apply (log_le_log_iff (Nat.cast_pos.mpr (LatePrivateCutoffs.counter_pos k N j)) (exp_pos _)).mp
  rw [log_exp]
  exact ((div_lt_iff₀ hp).mp below).le

theorem window_room (k : ℕ) (i : Fin 5) :
    visitRate k i+windowRate i≤base k+reserve k/2+9603/10000 := by
  have numeric : (5-(i.val:ℝ))*(1077/6875)+1/10000+windowRate i≤(9603/10000:ℝ) := by
    fin_cases i <;> norm_num [windowRate]
  unfold visitRate
  linarith only [numeric]

def stages (k N : ℕ) (i : Fin 5) : ℝ :=
  (LateInternalGatePrices.genus (LatePrivateCutoffs.baseCutoff k N i):ℝ)+
  (LateInternalGatePrices.elliptic (target N i):ℝ)

theorem window_bound {k : ℕ} (late : 15≤k) (i : Fin 5) : ∀ᶠ N : ℕ in atTop,
    ∀ columns used : ℕ,used≤(LatePrivateCutoffs.caps k N columns).visits i →
    (used:ℝ)*stages k N i≤2*exp ((base k+reserve k/2+9603/10000)*H N) := by
  filter_upwards [base_bound late,fast_bound i,visits_bound late i,timeTop.eventually_gt_atTop 0]
    with N slow fast visits hp
  intro columns used fits
  have count := (Nat.cast_le.mpr fits : (used:ℝ)≤_).trans (visits columns)
  have gate : stages k N i≤2*exp (windowRate i*H N) := by
    unfold stages
    linarith only [slow i,fast]
  have nonneg : 0≤stages k N i :=
    add_nonneg (Nat.cast_nonneg (LateInternalGatePrices.genus (LatePrivateCutoffs.baseCutoff k N i)))
      (Nat.cast_nonneg (LateInternalGatePrices.elliptic (target N i)))
  calc
    _ ≤ exp (visitRate k i*H N)*(2*exp (windowRate i*H N)) :=
      mul_le_mul count gate nonneg (exp_pos _).le
    _ = 2*exp ((visitRate k i+windowRate i)*H N) := by rw [add_mul,exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (window_room k i) hp.le)) (by norm_num)

theorem pivot_room {k : ℕ} (late : 15≤k) :
    base k+reserve k/2+9605/10000≤PrintedScheduleCoefficient.pivot k-1/2000 := by
  have lower := (NativeLateMainSchedule.tightBase late).1
  change (96149971/100000000:ℝ)≤base k at lower
  have ep : 0<epsilon k := by unfold epsilon; positivity
  have z : 0≤reserve k := by unfold reserve; positivity
  have up : 0≤du k := by unfold du; linarith only [lower]
  have prod := mul_nonneg up (pow_nonneg ep.le 3)
  unfold PrintedScheduleCoefficient.pivot LateAuxiliarySchedule.charge
  linarith only [lower,ep.le,z,prod]

/-- Five bounds apply simultaneously for each fixed late schedule. The
polynomial must dominate the paid local arithmetic and traversal per
stage. The exponential gap below the pivot is independent of the index. -/
theorem aggregate {k : ℕ} (late : 15≤k) (C : ℝ) (Cp : 0<C) (d : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ columns : ℕ,∀ used : Fin 5→ℕ, (∀ i,used i≤(LatePrivateCutoffs.caps k N columns).visits i) →
    C*((N.size:ℝ)+1)^d*(∑ i : Fin 5,(used i:ℝ)*stages k N i)≤
      exp ((PrintedScheduleCoefficient.pivot k-1/2000)*H N) := by
  filter_upwards [eventually_all.mpr (window_bound late),
    LateInternalOverhead.polynomial (1/5000) (10*C) (by norm_num) (by positivity) d,
    timeTop.eventually_gt_atTop 0] with N windows poly hp
  intro columns used fits
  let c := base k+reserve k/2+(9603/10000:ℝ)
  have sum : (∑ i : Fin 5,(used i:ℝ)*stages k N i)≤10*exp (c*H N) := calc
    _ ≤ ∑ _i : Fin 5,2*exp (c*H N) := Finset.sum_le_sum (fun i _=>windows i columns (used i) (fits i))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  calc
    _ ≤ C*((N.size:ℝ)+1)^d*(10*exp (c*H N)) := mul_le_mul_of_nonneg_left sum (by positivity)
    _ = (10*C*((N.size:ℝ)+1)^d)*exp (c*H N) := by ring
    _ ≤ exp ((1/5000:ℝ)*H N)*exp (c*H N) := mul_le_mul_of_nonneg_right poly (exp_pos _).le
    _ = exp ((base k+reserve k/2+9605/10000)*H N) := by rw [←exp_add]; congr 1; dsimp only [c]; ring
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (pivot_room late) hp.le)

/-- The actual merged screen uses a sequential genus cursor on the same
word, including its unused suffix and the residual seen by the streaming
elliptic caller. -/
theorem native_gate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (cap B y z L a : ℕ) (ap : 0<a) :
    (ReachedFastGateDraft.combinedReader rh grh test cap B y z L a ap).read =
      SmallFactorStreamedTrials.thenRead (SmallFactorStreamedWalk.execute rh grh y L cap a ap)
        (fun u => ((ReachedFastGateDraft.walk rh grh test B z L cap (SmallPart.extract y u).2
          (FastEllipticMergedReport.residualPositive y u)).bind
            (fun v=>FairStoppedSuffix.Reader.done (FastEllipticMergedReport.mergeTree y u v))).read) := by
  rw [ReachedFastGateDraft.combinedReader,SmallFactorStreamedTrials.read_bind,SmallFactorStreamedWalk.agrees]

open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorFairBlocks (depth_bind depth_map depth_word digit)

theorem scalar_depth (a b s : ℕ) : (ReachedFastScalarDraft.draw a b s).depth≤s*b := by
  induction s with
  | zero => simp only [ReachedFastScalarDraft.draw,Reader.depth,Nat.zero_mul,le_rfl]
  | succ s ih =>
    rw [ReachedFastScalarDraft.draw,Nat.succ_mul]
    refine (depth_bind _ _ (s*b) ?_).trans ?_
    · intro d
      split
      · exact Nat.zero_le _
      · exact ih
    · have word : (digit b).depth≤b := (depth_map _ _).trans (depth_word b)
      exact (Nat.add_le_add_right word _).trans_eq (Nat.add_comm _ _)

private theorem after_two_depth (a b s : ℕ) (u : Fin a) (x : Option (Fin a)) :
    (ReachedFastTrialDraft.afterTwo a b s u x).depth≤s*b := by
  cases x with
  | none => exact Nat.zero_le _
  | some v =>
    unfold ReachedFastTrialDraft.afterTwo
    exact (depth_map _ _).trans (scalar_depth a b s)

private theorem after_one_depth (a b s : ℕ) (x : Option (Fin a)) :
    (ReachedFastTrialDraft.afterOne a b s x).depth≤2*(s*b) := by
  cases x with
  | none => exact Nat.zero_le _
  | some u =>
    unfold ReachedFastTrialDraft.afterOne
    apply (depth_bind _ _ (s*b) (after_two_depth a b s u)).trans
    exact (Nat.add_le_add_right (scalar_depth a b s) _).trans_eq (two_mul _).symm

theorem trial_depth (a : ℕ) [NeZero a] (test : ℕ→Bool) (y w s : ℕ) :
    (ReachedFastTrialDraft.trialReader a test y w s).depth≤3*(s*a.size) := by
  unfold ReachedFastTrialDraft.trialReader ReachedFastTrialDraft.tripleReader
  apply (depth_map _ _).trans
  apply (depth_bind _ _ (2*(s*a.size)) (after_one_depth a a.size s)).trans
  exact (Nat.add_le_add_right (scalar_depth a a.size s) _).trans_eq (by ring)

private theorem first_depth {A : Type*} (r : Reader (Option A)) (n b : ℕ) (fit : r.depth≤b) :
    (ReachedFastTrialDraft.firstReader r n).depth≤n*b := by
  induction n with
  | zero => simp only [ReachedFastTrialDraft.firstReader,Reader.depth,Nat.zero_mul,le_rfl]
  | succ n ih =>
    rw [ReachedFastTrialDraft.firstReader,Nat.succ_mul]
    refine (depth_bind _ _ (n*b) ?_).trans ?_
    · intro a
      cases a with
      | none => exact ih
      | some v => exact Nat.zero_le _
    · exact (Nat.add_le_add_right fit _).trans_eq (Nat.add_comm _ _)

theorem fast_node_depth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (B y L a : ℕ) (ap : 0<a) :
    (ReachedFastGateDraft.node rh grh test B y L a ap).depth≤
      FastEllipticSchedule.trials a y L*(3*(B^4*a.size)) := by
  unfold ReachedFastGateDraft.node
  cases _h : SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a 0 ap with
  | one eq => exact Nat.zero_le _
  | prime p => exact Nat.zero_le _
  | divide d => exact Nat.zero_le _
  | compress q => exact Nat.zero_le _
  | curves _gt _notPrime =>
    letI : NeZero a := ⟨ap.ne'⟩
    apply (depth_map _ _).trans
    exact first_depth _ _ _ (trial_depth a test y (FastEllipticSchedule.width y) (B^4))

private theorem walk_depth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (B y L cap K : ℕ)
    (paid : ∀a : ℕ,∀ ap : 0<a,a≤cap → (ReachedFastGateDraft.node rh grh test B y L a ap).depth≤K) :
    ∀ h a : ℕ,∀ ap : 0<a,a≤cap →
      (ReachedFastGateDraft.walk rh grh test B y L h a ap).depth≤SmallFactorTreePrice.charge a*K := by
  intro h
  induction h with
  | zero => intro a _ap _fit; exact Nat.zero_le _
  | succ h ih =>
    intro a ap fit
    rw [ReachedFastGateDraft.walk]
    by_cases one : a=1
    · subst a
      simp only [ReachedFastGateDraft.node,SmallFactorLiteralPrepare.prepareWith,dite_true,
        Reader.bind,SmallFactorFairTree.after,Reader.depth,Nat.zero_le]
    have actual := SmallFactorTreePrice.chargePositive (show 1<a by omega)
    have sum : K+(SmallFactorTreePrice.charge a-1)*K=SmallFactorTreePrice.charge a*K := by
      rw [Nat.add_comm,←Nat.succ_mul]
      exact congrArg (fun j=>j*K) (show (SmallFactorTreePrice.charge a-1).succ=SmallFactorTreePrice.charge a by omega)
    refine (depth_bind _ _ ((SmallFactorTreePrice.charge a-1)*K) ?_).trans
      ((Nat.add_le_add_right (paid a ap fit) _).trans sum.le)
    intro out
    cases out with
    | one eq => exact Nat.zero_le _
    | prime hp => exact Nat.zero_le _
    | exhausted big => exact Nat.zero_le _
    | divide d =>
      have fact := SmallFactorDispatcher.divideFacts d
      have left := ih d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit)
      have right := ih (a/d.val) (by omega) (fact.2.1.le.trans fit)
      have split := Nat.mul_le_mul_right K (SmallFactorTreeGuarantee.chargeOfSplit d)
      rw [Nat.add_mul] at split
      exact (depth_bind _ _ (SmallFactorTreePrice.charge (a/d.val)*K)
        (fun _ => (depth_map _ _).trans right)).trans ((Nat.add_le_add_right left _).trans split)
    | compress p =>
      have child := ih p.base (by have := p.base_ge; omega) (p.base_lt.le.trans fit)
      exact ((depth_map _ _).trans child).trans (Nat.mul_le_mul_right K (SmallFactorTreeGuarantee.chargeOfPower p))

private theorem trials_mono {a cap y L : ℕ} (fit : a≤cap) :
    FastEllipticSchedule.trials a y L≤FastEllipticSchedule.trials cap y L := by
  unfold FastEllipticSchedule.trials
  have small : a.size+y.size+1≤cap.size+y.size+1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.size_le_size fit) _) _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 2))

theorem fast_depth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ→Bool) (B y L h a cap : ℕ) (ap : 0<a) (fit : a≤cap) :
    (ReachedFastGateDraft.walk rh grh test B y L h a ap).depth≤
      (2*cap.size)*(FastEllipticSchedule.trials cap y L*(3*(B^4*cap.size))) := by
  let K := FastEllipticSchedule.trials cap y L*(3*(B^4*cap.size))
  have paid (x : ℕ) (xp : 0<x) (le : x≤cap) : (ReachedFastGateDraft.node rh grh test B y L x xp).depth≤K :=
    (fast_node_depth rh grh test B y L x xp).trans (Nat.mul_le_mul (trials_mono le)
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (B^4) (Nat.size_le_size le))))
  exact (walk_depth rh grh test B y L cap K paid h a ap fit).trans (Nat.mul_le_mul_right _
    ((SmallFactorTreePrice.chargeBits ap).trans (Nat.mul_le_mul_left 2 (Nat.size_le_size fit))))

/-- The actual five caller parameters only permit `N.size^4` scalar
retries per coordinate. The cofactor recursion has a separate linear
bound in `N.size`. -/
theorem five_depth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N a : ℕ) (i : Fin 5) (ap : 0<a) (fit : a≤N) :
    (ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test N N.size
      (LatePrivateCutoffs.baseCutoff k N i) (target N i) N.size a ap).depth≤
      (2*N.size)*(SmallFactorFairTree.bitsPerNode N (LatePrivateCutoffs.baseCutoff k N i) N.size+
        FastEllipticSchedule.trials N (target N i) N.size*(3*(N.size^4*N.size))) := by
  let y := LatePrivateCutoffs.baseCutoff k N i
  let z := target N i
  let bound := FastEllipticSchedule.trials N z N.size*(3*(N.size^4*N.size))
  unfold ReachedFastGateDraft.combinedReader
  refine (depth_bind _ _ ((2*N.size)*bound) ?_).trans ?_
  · intro u
    dsimp only
    apply (depth_map _ _).trans
    exact fast_depth rh grh NativeLiteralPrimeTest.test N.size z N.size N
      (SmallPart.extract y u).2 N (FastEllipticMergedReport.residualPositive y u)
      ((Nat.le_of_dvd ap (FastEllipticMergedReport.residualDvd y u)).trans fit)
  · rw [Nat.mul_add]
    exact Nat.add_le_add_right ((SmallFactorFairTree.depth rh grh y N.size N N a ap fit).trans
      (Nat.mul_le_mul_right _ ((SmallFactorTreePrice.chargeBits ap).trans
        (Nat.mul_le_mul_left 2 (Nat.size_le_size fit))))) _

end BitScreenPrice

set_option linter.hashCommand false in
#print axioms BitScreenPrice.cutoff_rate
set_option linter.hashCommand false in
#print axioms BitScreenPrice.fast_bound
set_option linter.hashCommand false in
#print axioms BitScreenPrice.aggregate
set_option linter.hashCommand false in
#print axioms BitScreenPrice.native_gate
set_option linter.hashCommand false in
#print axioms BitScreenPrice.fast_node_depth
set_option linter.hashCommand false in
#print axioms BitScreenPrice.five_depth
