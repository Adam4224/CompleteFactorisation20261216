module

public import MainPrivatePrintedScarcity

@[expose] public section

/-! Astra 6.2. The printed shared-class density and private row
quorum leave a vanishing native debit. External public continuation
failure remains visible on its true stopped trace. -/
noncomputable section
namespace MainPrivatePrintedEpochLimit
open Finset Filter Real IntegerInputScales FifthOwnRationalPopulation
open MainPrivatePrintedScarcity MainPrivateEpochSuccess MainPrivateStoppedClassLaw
open MainPrivateStoppedDriver MainPrivateJointSign
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiPhysicalPrivateRow
open scoped Classical BigOperators Topology
set_option maxRecDepth 15500
set_option maxHeartbeats 2700000

def tiny : ℝ := 1/32000000000
def columnsRate : ℝ := 9614997/10000000
def meanRate : ℝ := columnsRate+6*tiny

def nativeDebit (N : ℕ) : ℝ :=
  4*exp (-meanRate*H N)+6*exp (-(5/32000000000:ℝ)*H N)

theorem native_vanishes : Tendsto nativeDebit atTop (𝓝 0) := by
  have decay (c : ℝ) (positive : 0<c) :
      Tendsto (fun N : ℕ => exp (-c*H N)) atTop (𝓝 0) := by
    have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (timeTop.const_mul_atTop positive))
    simpa only [Function.comp_def,neg_mul] using h
  have x := (decay meanRate (by norm_num [meanRate,columnsRate,tiny])).const_mul (4:ℝ)
  have y := (decay (5/32000000000) (by norm_num)).const_mul (6:ℝ)
  simpa only [mul_zero,add_zero] using! x.add y

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem row_debit {k : ℕ} (hK : cap (u*v)≤2^k) (S : Finset (Reduced (u*v)))
    (I : Classes u v) (rows : ℕ) (mpos : 0<slotsMean hK S I)
    (room : (rows:ℝ)≤slotsMean hK S I/2) :
    rowDebit hK S I rows≤4/slotsMean hK S I := by
  let m := slotsMean hK S I
  let p := singleMass hK (fun T : Classes u v => covered S (I*T^2))
  have nonneg : 0≤p := by
    dsimp only [p]
    unfold singleMass
    exact sum_nonneg (fun c _ => by
      by_cases h : covered S (I*c^2)
      · simpa only [if_pos h,pointWeight] using pointWeight_nonneg hK c
      · simp only [if_neg h,le_refl])
  change m*(1-p)/(m-(rows:ℝ))^2≤4/m
  have d0 : 0<m/2 := by positivity
  have d : m/2≤m-(rows:ℝ) := by linarith only [room]
  calc
    _ ≤ m/(m-(rows:ℝ))^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [nonneg,mpos,mul_nonneg mpos.le nonneg]
    _ ≤ m/(m/2)^2 := by
      apply div_le_div_of_nonneg_left mpos.le (sq_pos_of_pos d0)
      exact sq_le_sq.mpr (by rwa [abs_of_pos d0,abs_of_pos (d0.trans_le d)])
    _ = _ := by field_simp [mpos.ne'] <;> ring

theorem row_room (pages : ℕ) (pagesPos : 0<pages)
    (pagesFit : (pages:ℝ)≤exp ((columnsRate+tiny)*H (u*v)))
    (large : 32≤exp ((5*tiny)*H (u*v))) :
    ((printedCaps (u*v) pages).rows:ℝ)≤exp (meanRate*H (u*v))/2 := by
  have eight := KalaiExactCoin.block_bounds (8*pages) (Nat.mul_pos (by decide) pagesPos)
  have raw : (printedCaps (u*v) pages).rows<16*pages := by
    change 2^Nat.clog 2 (8*pages)<16*pages
    exact eight.2.trans_eq (by ring)
  have e : exp (meanRate*H (u*v))=
      exp ((5*tiny)*H (u*v))*exp ((columnsRate+tiny)*H (u*v)) := by
    rw [←exp_add]
    congr 1
    unfold meanRate
    ring
  rw [e]
  have raw' : ((printedCaps (u*v) pages).rows:ℝ)≤16*(pages:ℝ) := by exact_mod_cast raw.le
  have amount := mul_le_mul large pagesFit (Nat.cast_nonneg pages) (by positivity : (0:ℝ)≤exp ((5*tiny)*H (u*v)))
  linarith only [raw',amount]

private theorem raw_lower : ∀ᶠ N : ℕ in atTop,
    exp ((76769986811/44000000000-tiny)*H N)≤(printedRaw N:ℝ) := by
  have lim : Tendsto (fun N : ℕ => log (printedRaw N:ℝ)/H N) atTop
      (𝓝 (76769986811/44000000000:ℝ)) := raw_limit
  have gap : (76769986811/44000000000-tiny:ℝ)<76769986811/44000000000 := by norm_num [tiny]
  filter_upwards [lim.eventually (lt_mem_nhds gap),timeTop.eventually_gt_atTop 0] with N h pos
  have pR : (0:ℝ)<printedRaw N := by unfold printedRaw; positivity
  exact (exp_le_exp.mpr ((lt_div_iff₀ pos).mp h).le).trans_eq (exp_log pR)

theorem actual_mean {k : ℕ} (hK : cap (u*v)≤2^k) (S : Finset (Reduced (u*v))) (I : Classes u v)
    (fit : ¬MainPhysicalPrivateQuota.misses positive hK S tiny) (good : GoodShared S I)
    (raw : exp ((76769986811/44000000000-tiny)*H (u*v))≤(printedRaw (u*v):ℝ)) :
    exp (meanRate*H (u*v))≤slotsMean hK S I := by
  have e : exp ((76769986811/44000000000-tiny)*H (u*v))*
      exp (-((1077/1375+tiny)*H (u*v))) = exp (meanRate*H (u*v)) := by
    rw [←exp_add]
    congr 1
    unfold meanRate columnsRate tiny
    ring
  rw [←e]
  exact (mul_le_mul_of_nonneg_right raw (exp_nonneg _)).trans (original_slots_mean hK S tiny fit I good)

theorem eventual_native_inputs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) (k : ℕ) (hK : cap (u*v)≤2^k)
        (S : Finset (Reduced (u*v))) (pages : ℕ),
      0<pages → (pages:ℝ)≤exp ((columnsRate+tiny)*H N) →
      ¬MainPhysicalPrivateQuota.misses positive hK S tiny →
      ∀ I : Classes u v,GoodShared S I →
      ((printedCaps (u*v) pages).rows:ℝ)<slotsMean hK S I ∧
        rowDebit hK S I (printedCaps (u*v) pages).rows+
          ((∑ j,windowDebit hK I j)+launchDebit hK I)≤nativeDebit N := by
  have cr : 0<(5*tiny:ℝ) := by norm_num [tiny]
  have limit := ((tendsto_exp_atTop.comp (timeTop.const_mul_atTop cr)).eventually_ge_atTop 32)
  filter_upwards [eventual_scarcity rh grh,raw_lower,limit] with N scarcity rl time
  intro odd rough u v hu hv eq k hK S pages pagesPos cap fit I good
  subst N
  have mean := actual_mean hK S I fit good rl
  have mpos := (exp_pos _).trans_le mean
  have rooms := (row_room (u:=u) (v:=v) pages pagesPos cap time).trans
    (div_le_div_of_nonneg_right mean (by norm_num))
  have fall := (row_debit hK S I (printedCaps (u*v) pages).rows mpos rooms).trans
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (exp_pos _) mean)
  have expected : 4/exp (meanRate*H (u*v))=4*exp (-meanRate*H (u*v)) := by
    rw [neg_mul,exp_neg,div_eq_mul_inv]
  rw [expected] at fall
  constructor
  · exact rooms.trans_lt (by linarith only [mpos])
  · exact add_le_add fall (scarcity odd rough u v rfl k hK I)

variable {FieldIndex Aux B Payload : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

theorem eventual_verified_success (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) (k : ℕ) (hK : cap (u*v)≤2^k)
        (cop : u.Coprime (3*v)) (S : Finset (Reduced (u*v))) (pages : ℕ)
        (tapes : PublicTapes u v Payload)
        (solver : CheckedSolver (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
          (K:=K) (Atom:=Atom) (Probe:=Probe) (printedRaw (u*v))) (publicDebit : ℝ),
      0<pages → (pages:ℝ)≤exp ((columnsRate+tiny)*H N) →
      ¬MainPhysicalPrivateQuota.misses positive hK S tiny →
      0≤1-(nativeDebit N+publicDebit) →
      (∀ I,GoodShared S I → physicalEventMass hK (publicFailure pages tapes solver S I)≤publicDebit) →
      exp (-(tiny*H N))*(1-(nativeDebit N+publicDebit))/2 ≤
        physicalEventMass hK (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
          (verified (printedCaps (u*v) pages) tapes solver (t 0) (fun i => t i.succ)).isSome) := by
  filter_upwards [eventual_native_inputs rh grh,MainRoutedSchedule.windowBounds] with N bounds widths
  intro odd rough u v hu hv eq k hK cop S pages tapes solver publicDebit pagesPos pagesFit fit sign law
  subst N
  have B := bounds odd rough u v rfl k hK S pages pagesPos pagesFit fit
  have windows (j : Fin 5) p (hp : MainRoutedSchedule.Tagged (u*v) j p) :
      p≤MainPrivateScreenReports.cutoff (u*v) j :=
    MainPrivateScreenRepresented.bound_cutoff (fun i s h => (widths i s h).2) hp
  exact printed_epoch_success pages tapes solver hK cop S tiny (nativeDebit (u*v)+publicDebit) sign fit
    windows (fun I good => (B I good).1) (fun I good => add_le_add (B I good).2 (law I good))

end MainPrivatePrintedEpochLimit
