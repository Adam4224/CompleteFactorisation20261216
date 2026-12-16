module

public import NativeAuxiliaryAcceptedDisintegrate
public import NativeAuxiliaryAcceptedCount

@[expose] public section

/-! Astra 6.2. The original displayed auxiliary observation records an
early nonunit denominator as a zero count. On returned fields this
agrees with the complete-word count. -/
noncomputable section
namespace DisplayedAuxiliaryGuarded
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySignedScales AuxiliaryDividedAnchors
open OriginalMainCalibration
open AuxiliaryPrintedNativeMoments (weight)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open NativeAuxiliaryAcceptedInputs NativeAuxiliaryAcceptedGuards
open FiniteExpectation OriginalFieldLaw
open scoped Classical Topology BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def count {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M) (a : Address q) (xs : Ω) : ℝ :=
  if IsUnit (a.1:ZMod N) then E.Z a xs else 0

def nonunit {N q : ℕ} {Ω : Type*} (x : Joint (q:=q) Ω) : Prop := ¬IsUnit (x.1.1:ZMod N)

theorem compareOriginal {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M)
    (Y Yg : Joint (q:=q) Ω→ℝ)
    (same : ∀x, ¬nonunit (N:=N) x → Yg x=Y x)
    (bad : ∀x,nonunit (N:=N) x → Yg x≤1)
    (nn : ∀x,0≤Y x) :
    (original E).mean Yg≤(original E).mean Y+(original E).prob (nonunit (N:=N)) := by
  rw [Law.prob,←Law.mean_add]
  apply (original E).mono
  intro x _
  by_cases h : nonunit (N:=N) x
  · rw [if_pos h]
    exact (bad x h).trans (le_add_of_nonneg_left (nn x))
  · rw [if_neg h,add_zero,same x h]

theorem compareAccepted {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M) (ap : 0<fraction E)
    (unit : ∀x,guard E x → ¬nonunit (N:=N) x)
    (Y Yg : Joint (q:=q) Ω→ℝ)
    (same : ∀x, ¬nonunit (N:=N) x → Yg x=Y x) :
    (law E).mean Yg=(law E).mean Y := by
  apply (law E).congr
  intro x hx
  exact same x (unit x (NativeAuxiliaryAcceptedDisintegrate.support E ap x hx).2.2)

theorem machineUnit {N n q e : ℕ} [NeZero N] [NeZero q]
    (jp : 0<N.size) (R : Row) (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (o : PhysicalPointTest.Request e)
    (env : 0<envSize (height d N)) (wp : 0<avg q (height d N) (weight N f))
    (w0 : ∀Q∈fieldPrimes (height d N),∀t∈labels q (height d N) Q,0≤weight N f Q t) :
    ∀x,guard (machine jp R p f o env wp w0) x → ¬nonunit (N:=N) x := by
  intro x h neg
  exact forbidden (f x.1.1 x.1.2.1) neg x.2 h

private theorem nonunitBound {N q M : ℕ} [NeZero q] {Ω : Type*} (E : Experiment Ω q M)
    (lower : (1/8:ℝ)≤avg q M E.w)
    (upper : ∀Q∈fieldPrimes M,∀t∈labels q M Q,E.w Q t≤3)
    {δ : ℝ} (dp : 0≤δ) (raw : originalMean M (fun Q _=>if IsUnit (Q:ZMod N) then 0 else 1)≤δ) :
    (original E).prob (nonunit (N:=N))≤24*δ := by
  let J : ℕ→ℝ:=fun Q=>if IsUnit (Q:ZMod N) then 0 else 1
  have j0 : ∀Q,0≤J Q:=fun Q=>by dsimp only [J];split <;> norm_num
  unfold Law.prob
  rw [meanFormula]
  apply (div_le_iff₀ E.wm).mpr
  have z : avg q M (fun Q t=>E.w Q t*(E.localLaw ⟨Q,t⟩).mean
      (fun x=>if nonunit (N:=N) (⟨⟨Q,t⟩,x⟩ : Joint (q:=q) Ω) then 1 else 0))=
      avg q M (fun Q t=>E.w Q t*J Q) := by
    apply le_antisymm <;> apply avgMono <;> intro Q _ t _
    · by_cases qu : IsUnit (Q:ZMod N) <;> simp [nonunit,qu,J,Law.mean_const]
    · by_cases qu : IsUnit (Q:ZMod N) <;> simp [nonunit,qu,J,Law.mean_const]
  rw [z]
  have v:=avgMono (q:=q) (M:=M) (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (upper Q hQ t ht) (j0 Q))
  have le : avg q M (fun Q t=>E.w Q t*J Q)≤3*δ:=by
    apply v.trans
    rw [avgScale]
    exact mul_le_mul_of_nonneg_left ((avgRationalBound (q:=q) E.env J j0).trans raw) (by norm_num)
  exact le.trans (by nlinarith only [mul_le_mul_of_nonneg_left lower dp])

theorem originalNonunit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],
    ∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0) (jp : 0<N.size),
    let M := height d N
    let f := base.form
    ∀ (env : 0<envSize M) (wp : 0<avg q M (weight N f))
      (w0 : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤weight N f Q t),
    let E := machine (q:=q) jp R p f o.ask env wp w0
    (original E).prob (nonunit (N:=N))≤24*exp (-(K*H N)) := by
  filter_upwards [NativeAuxiliaryAcceptedGuards.nonunits rh K kp,
    AuxiliaryPrintedNativeMoments.original rh grh row ω ω0,
    NativeAuxiliaryAcceptedInputs.labelData rh grh row ω ω0] with N nonunit labels weights
  intro nz n q p inst deg pp tag pc kind req rough B₂ mon irr bd base o jp M f env wp w0 E
  have wl := (labels n q p deg pp tag pc kind req rough B₂ mon irr bd base o).1
  exact nonunitBound E wl (fun Q hQ t ht=>
    (weights n q p deg pp tag kind req rough B₂ mon irr bd base o Q hQ t ht).2.2.1) (exp_pos _).le nonunit

end DisplayedAuxiliaryGuarded
