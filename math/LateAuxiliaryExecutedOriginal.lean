module

public import LateAuxiliaryRecursiveSearch

@[expose] public section

/-! Astra 6.2. The full physical late auxiliary fixed-field search,
with both actual numerical recognizers and the actual setup validity. -/
noncomputable section
namespace LateAuxiliaryExecutedOriginal
open Filter Finset FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryExecutedSchedule LateAuxiliaryExecutedTree LateAuxiliaryRecursiveSearch
open LateAuxiliaryExecutionCounts (good phase)
open GuardedCantorRecognition (PublishedFibres)
open MainParentChildIncidences (tapeForm)
open MainInternalDepthFirst (budgetScale)
open AuxiliaryExecutedFrame (Mode)
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 10500000

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : PublishedFibres)
    {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n : ℕ,n+2=fieldDegree j N →
    (∀q : ℕ,q.Prime → q≤AuxiliaryPrintedScales.alphabet mainD 1024 N → ¬q∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (jp : 0<N.size),
    ∀Q∈fieldPrimes (fieldHeight j N),∀r∈offsets (fieldHeight j N),
    ∀xs : List (Option ℤ),AuxiliaryExecutedHeight.Supported N xs →
    xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) →
    PhysicalAcceptedMoments.accept (N:=N) Q r (base.form Q r) xs →
    ∀p : ℕ,p.Prime → baseCut j N<p → p≤parentAt j (first j) N →
    good j N Q r (first j) (.source p) (base.form Q r) xs (status j N base.form jp (rest j)) jp →
    ∀bad : ℤ,
      budgetScale N*((univ : Finset (SourceTape j N Q r p)).filter (fun bits=>
        (LateAuxiliaryExecutedTree.source j N Q r p (tapeForm Q r (base.form Q r) xs) bad bits).failedFlag=true)).card≤
        Fintype.card (SourceTape j N Q r p) := by
  let Rset := (table j).toFinset
  have chosen : ∀R : Rset,∀ᶠ N : ℕ in atTop,∀(n : ℕ) (m : Mode),n+2=fieldDegree j N →
      m.valid (baseCut j N) → N.Coprime m.tag → LateAuxiliaryDensity.requests j R.val N m.parent m.tag →
      (∀p : ℕ,p.Prime → p≤baseCut j N → ¬p∣N) →
      ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) B₂) (jp : 0<N.size),
      ∀Q∈fieldPrimes (fieldHeight j N),∀r∈offsets (fieldHeight j N),¬Q∣N →
      ∀xs : List (Option ℤ), (m.parent=1 ∨ marked Q r (base.form Q r) (phase m) xs) →
      ∀later : LateAuxiliaryExecutionCounts.State,good j N Q r R.val m (base.form Q r) xs later jp →
      LateAuxiliaryReachedCell.Rated j N Q r R.val m (tapeForm Q r (base.form Q r) xs)
        (LateAuxiliaryExecutionCounts.clean j N Q r R.val m (base.form Q r) xs later) :=
    fun R=>LateAuxiliaryReachedCell.physical rh grh late (List.mem_toFinset.mp R.property)
  have δ := LateAuxiliaryExecutionArithmetic.auxDegree late
  filter_upwards [LateAuxiliaryExecutedFrame.numeric rh lpp late,LateAuxiliaryExecutionArithmetic.coefficients late,
    LateAuxiliaryExecutedSchedule.widths late,allChildCaps late,PhysicalAuxiliaryBaseCenter.scales (du j) δ.1 δ.2,
    eventually_all.mpr chosen] with N num height geo firstChild scale prices
  intro nz n deg rough B₂ mon irr bd base jp Q hQ r hr xs support done accepted p prime lo hi ready bad
  have len : xs.length=n+2 := by rw [done]; simp [VectorCoefficientLaw.listed]
  have retained := PhysicalFieldSetup.returned _ _ _ _ _ accepted
  have alive : ¬Q∣N := (fieldPrimeData hQ).1.coprime_iff_not_dvd.mp
    ((ZMod.isUnit_iff_coprime Q N).mp retained.qUnit)
  have hiBR : p≤AuxiliaryPrintedScales.alphabet mainD 1024 N := LateAuxiliaryExecutedSchedule.firstCap j N ▸ hi
  have lowerRough : ∀q : ℕ,q.Prime → q≤baseCut j N → ¬q∣N :=
    fun q pr h=>rough q pr (h.trans (lo.le.trans hiBR))
  have ctx : FieldContext j N n Q r base.form xs jp := by
    refine ⟨num.1,num.2.1,deg,scale.1,hQ,hr,(base.valid Q hQ r hr).2.2.2.1,len,retained.complete,done,?_ ,
      rough,num.2.2.1,num.2.2.2,fun R row=>⟨(geo R row).1,(geo R row).2.1,(geo R row).2.2.1⟩,firstChild,?_⟩
    · have f := height deg base Q hQ r hr xs support
      simpa only [tapeForm,←done] using f
    · intro R row m valid req ad b pass
      have tag : N.Coprime m.tag := by
        cases m with
        | internal q s => exact Nat.coprime_one_right _
        | source p0 =>
          have bound : p0≤parentAt j R N := by
            cases source : R.source with
            | true => exact (show p0≤parentAt j R N ∧ 1≤childAt j R N by simpa only [LateAuxiliaryDensity.requests,
                source,if_true,Mode.tag,Mode.parent] using req).1
            | false =>
              have eq : p0=1 := (show p0=1 ∧ 1≤parentAt j R N from by simpa only [LateAuxiliaryDensity.requests,
                source,Bool.false_eq_true,if_false,Mode.tag,Mode.parent] using req).1
              exact (valid.1.ne_one eq).elim
          have BR : p0≤AuxiliaryPrintedScales.alphabet mainD 1024 N := by
            cases source : R.source with
            | false =>
              have eq : p0=1 := (show p0=1 ∧ 1≤parentAt j R N from by simpa only [LateAuxiliaryDensity.requests,
                source,Bool.false_eq_true,if_false,Mode.tag,Mode.parent] using req).1
              exact (valid.1.ne_one eq).elim
            | true =>
              have sameR : R=first j := by
                rcases List.mem_cons.mp row with eq|tl
                · exact eq
                · have no := (restRows j R tl).2
                  rw [no] at source
                  nomatch source
              exact (LateAuxiliaryExecutedSchedule.firstCap j N) ▸ (sameR ▸ bound)
          exact (valid.1.coprime_iff_not_dvd.mpr (rough p0 valid.1 BR)).symm
      exact prices ⟨R,List.mem_toFinset.mpr row⟩ n m deg valid tag req lowerRough B₂ mon irr bd base jp Q hQ r hr
        alive xs ad b pass
  exact LateAuxiliaryRecursiveSearch.source ctx late prime lo hi bad ready

end LateAuxiliaryExecutedOriginal
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedOriginal.physical
