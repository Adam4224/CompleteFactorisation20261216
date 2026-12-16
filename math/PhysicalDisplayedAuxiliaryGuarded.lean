module

public import DisplayedAuxiliaryGuarded
public import PhysicalDisplayedAuxiliaryRealized
public import PhysicalDisplayedAuxiliaryHalf

@[expose] public section

/-! Astra 6.2. The displayed all-row auxiliary realized moments and tails
with the physical early-denominator outcome recorded as a zero count. -/
noncomputable section
namespace PhysicalDisplayedAuxiliaryGuarded
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySignedScales AuxiliaryDividedAnchors
open OriginalMainCalibration
open AuxiliaryPrintedNativeMoments (weight)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open DisplayedAuxiliaryGuarded
open PhysicalDisplayedAuxiliaryHalf (failure)
open FiniteExpectation OriginalFieldLaw
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 23000

def originalRatio {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M)
    (x : Joint (q:=q) Ω) : ℝ :=
  |LateAuxiliaryDeficientRatio.second (E.localLaw x.1) (DisplayedAuxiliaryGuarded.count (N:=N) E x.1)-1|

def acceptedRatio {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M)
    (x : Joint (q:=q) Ω) : ℝ :=
  |LateAuxiliaryDeficientRatio.second (onFibre E x.1) (DisplayedAuxiliaryGuarded.count (N:=N) E x.1)-1|

def originalFailure {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M)
    (x : Joint (q:=q) Ω) : Prop :=
  failure (E.localLaw x.1) (DisplayedAuxiliaryGuarded.count (N:=N) E x.1) x.2

def acceptedFailure {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M)
    (x : Joint (q:=q) Ω) : Prop :=
  failure (onFibre E x.1) (DisplayedAuxiliaryGuarded.count (N:=N) E x.1) x.2

private theorem compare {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M)
    (ap : 0<fraction E) (unit : ∀x,guard E x → ¬nonunit (N:=N) x) :
    (original E).mean (originalRatio (N:=N) E)≤
        (original E).mean (PhysicalDisplayedAuxiliaryRealized.ratio E)+(original E).prob (nonunit (N:=N)) ∧
    (law E).mean (acceptedRatio (N:=N) E)=(law E).mean (PhysicalDisplayedAuxiliaryRealized.acceptedRatio E) ∧
    (original E).prob (originalFailure (N:=N) E)≤
        (original E).prob (fun x=>failure (E.localLaw x.1) (E.Z x.1) x.2)+(original E).prob (nonunit (N:=N)) ∧
    (law E).prob (acceptedFailure (N:=N) E)=(law E).prob (fun x=>failure (onFibre E x.1) (E.Z x.1) x.2) := by
  have same (x : Joint (q:=q) Ω) (h : ¬nonunit (N:=N) x) :
      DisplayedAuxiliaryGuarded.count (N:=N) E x.1=E.Z x.1 :=
    funext (fun _=>if_pos (Classical.not_not.mp h))
  have zero (x : Joint (q:=q) Ω) (h : nonunit (N:=N) x) :
      DisplayedAuxiliaryGuarded.count (N:=N) E x.1=(fun _=>0) := funext (fun _=>if_neg h)
  refine ⟨?_,?_,?_,?_⟩
  · apply compareOriginal E _ _ (fun x h=>by
      dsimp only [originalRatio,PhysicalDisplayedAuxiliaryRealized.ratio]
      rw [same x h]
      rfl) _ (fun x=>abs_nonneg _)
    intro x h
    dsimp only [originalRatio]
    rw [zero x h]
    simp only [LateAuxiliaryDeficientRatio.second,zero_pow (by decide : (2:ℕ)≠0),Law.mean_const,
      zero_div,zero_sub,abs_neg,abs_one,le_refl]
  · apply compareAccepted E ap unit
    intro x h
    dsimp only [acceptedRatio,PhysicalDisplayedAuxiliaryRealized.acceptedRatio]
    rw [same x h]
    rfl
  · unfold Law.prob
    exact compareOriginal E _ _ (fun x h=>by
      apply ite_cond_congr
      unfold originalFailure
      rw [same x h])
      (fun x _=>by split <;> norm_num) (fun x=>by split <;> norm_num)
  · unfold Law.prob
    exact compareAccepted E ap unit _ _ (fun x h=>by
      apply ite_cond_congr
      unfold acceptedFailure
      rw [same x h])

private theorem prices (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,
    24*exp (-(4*H N))≤ε/2 ∧ 24*exp (-(4*H N))≤(D N)^(-3*B N)/2 := by
  have p : Tendsto (fun N : ℕ=>24*exp (-(4*H N))) atTop (𝓝 0) := by
    have q : Tendsto (fun N : ℕ=>exp (-(4*H N))) atTop (𝓝 0) := by
      have j : Tendsto (fun N : ℕ=> (-(4:ℝ))*H N) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (by norm_num)).mpr timeTop
      simpa only [neg_mul,Function.comp_def] using tendsto_exp_atBot.comp j
    simpa only [mul_zero] using q.const_mul 24
  filter_upwards [p.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)),
    OriginalWeightedExcess.exponentialReserve 3 1 4 (by norm_num) (by norm_num) (by norm_num),
    Dtop.eventually_ge_atTop 48] with N e h dI
  have dp : 0<D N:=(by norm_num : (0:ℝ)<48).trans_le dI
  have divBound : exp (-(4*H N))≤(D N)^(-3*B N)/D N := by
    have b : exp (-(4*H N))≤(D N)^(-(3*B N+1)) := by simpa only [neg_mul] using h
    apply b.trans
    rw [neg_add,rpow_add dp,neg_mul,rpow_neg_one,←div_eq_mul_inv]
  have power0 : 0≤(D N)^(-3*B N):=rpow_nonneg dp.le _
  have x:=divBound.trans (div_le_div_of_nonneg_left power0 (by norm_num : (0:ℝ)<48) dI)
  exact ⟨e.le,by linarith only [x]⟩

def Result (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) (ε : ℝ) : Prop :=
    ∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    ∃ (jp : 0<N.size) (env : 0<envSize M) (wp : 0<avg q M (weight N f))
      (w0 : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤weight N f Q t),
    let E := machine (q:=q) jp R p f o.ask env wp w0
    (1:ℝ)/2≤fraction E ∧
      (original E).mean (originalRatio (N:=N) E)≤ε ∧ (law E).mean (acceptedRatio (N:=N) E)≤ε ∧
      (original E).prob (originalFailure (N:=N) E)≤(D N)^(-3*B N) ∧
      (law E).prob (acceptedFailure (N:=N) E)≤(D N)^(-3*B N)

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Result R ω ω0 N ε := by
  filter_upwards [PhysicalDisplayedAuxiliaryRealized.fixed rh grh row ω ω0 (ε/2) (half_pos ep),
    PhysicalDisplayedAuxiliaryHalf.fixed rh grh row ω ω0,
    DisplayedAuxiliaryGuarded.originalNonunit rh grh row ω ω0 4 (by norm_num),prices ε ep]
    with N r t nonunit pay
  intro nz odd rough n q p inst deg pp tag pc kind req roughSmall B₂ mon irr bd base o M f
  obtain ⟨jp,env,wp,w0,keep,r0,r1⟩:=r odd rough n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o
  obtain ⟨_,_,_,_,_,t0,t1⟩:=t odd rough n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o
  let E := machine (q:=q) jp R p f o.ask env wp w0
  have ap : 0<fraction E:=(by norm_num : (0:ℝ)<1/2).trans_le keep
  have nos := nonunit n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o jp env wp w0
  obtain ⟨rr,ra,tr,ta⟩:=compare E ap (machineUnit jp R p f o.ask env wp w0)
  refine ⟨jp,env,wp,w0,keep,?_,?_,?_,?_⟩
  · exact rr.trans ((add_le_add r0 (nos.trans pay.1)).trans_eq (by ring))
  · exact ra.trans_le (r1.trans (by linarith only [ep]))
  · exact tr.trans ((add_le_add t0 (nos.trans pay.2)).trans_eq (by ring))
  · exact ta.trans_le t1

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀R∈table,Result R ω ω0 N ε := by
  simp only [←List.mem_toFinset]
  exact (eventually_all_finset table.toFinset).mpr (fun R h=>fixed rh grh (List.mem_toFinset.mp h) ω ω0 ε ep)

end PhysicalDisplayedAuxiliaryGuarded
