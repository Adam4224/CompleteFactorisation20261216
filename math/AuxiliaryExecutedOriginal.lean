module

public import AuxiliaryExecutedRecursion

@[expose] public section

/-! Astra 6.2. A supplied good auxiliary source now runs both actual
all-input recognizers and every required continuation with the same
physical centered field and its independently drawn local blocks. -/
noncomputable section
namespace AuxiliaryExecutedOriginal
open Filter Finset FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryTwentyReferences
open AuxiliaryExecutedFrame AuxiliaryExecutedTree AuxiliaryPrintedFieldSupply
open AuxiliaryExecutedRecursion
open GuardedCantorRecognition (PublishedFibres)
open MainParentChildIncidences (tapeForm)
open MainInternalDepthFirst (budgetScale)
open scoped Classical Topology
set_option maxRecDepth 18500
set_option maxHeartbeats 8000000

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : PublishedFibres) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=degree d N →
    (∀q : ℕ,q.Prime → q≤alphabet mainD 1024 N → ¬q∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) B₂),∀Q∈fieldPrimes (height d N),∀r∈offsets (height d N),
    ∀xs : List (Option ℤ),AuxiliaryExecutedHeight.Supported N xs →
    xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) →
    ∀ p : ℕ,p.Prime → baseCap N<p → p≤parentCap first N →
    ¬AuxiliaryCleanSource.failed first N p base.form (fun q=>status N base.form rest q.val) Q r xs →
    ∀ bad : ℤ,
    budgetScale N*((univ : Finset (SourceTape N Q r p)).filter (fun bits=>
      (AuxiliaryExecutedTree.source N Q r p (tapeForm Q r (base.form Q r) xs) bad bits).failedFlag=true)).card≤
      Fintype.card (SourceTape N Q r p) := by
  have internalPrices := AuxiliaryObservedTape.allRows
    (fun R row=>AuxiliaryExecutedCellPrice.internal rh grh row)
  have allBR := AuxiliaryObservedTape.allRows
    (fun R row=>AuxiliaryPrintedFieldSupply.childBelowBR row)
  filter_upwards [AuxiliaryExecutedFrameGate.numeric rh lpp,AuxiliaryExecutedHeight.coefficients,
    AuxiliaryExecutedHeight.geometry,AuxiliaryFixedCenter.scales,AuxiliaryExecutedSchedule.childBelowFirst,
    allBR,internalPrices,AuxiliaryExecutedCellPrice.source rh grh]
    with N num height geo scale belowFirst belowBR internal source
  intro n deg rough B₂ mon irr bd base Q hQ r hr xs support done p prime lo hi good bad
  have len : xs.length=n+2 := by rw [done]; simp [VectorCoefficientLaw.listed]
  have complete : none∉xs := by
    rw [done]
    intro h
    obtain ⟨i,e⟩ := List.mem_ofFn.mp h
    exact Option.some_ne_none _ e
  have ctx : Fixed N n Q r base.form xs := by
    refine ⟨num.1,num.2.1,deg,scale.1,hQ,hr,(base.valid Q hQ r hr).2.2.2.1,len,complete,done,?_,
      rough,num.2.2.1,num.2.2.2,geo.2,geo.1,belowBR,belowFirst,?_⟩
    · have f := height deg base Q hQ r hr xs support
      simpa only [tapeForm,←done] using f
    · intro R row kind q fact lower upper s B mark acceptable
      have req : requests R N q 1 := by
        simp only [requests,kind,Bool.false_eq_true,if_false,true_and]
        exact upper
      have lowRough : ∀l : ℕ,l.Prime → l≤baseCap N → ¬l∣N := by
        have upperBase : baseCap N≤alphabet mainD 1024 N :=
          lo.le.trans ((firstCap N) ▸ hi)
        exact fun l lp lh=>rough l lp (lh.trans upperBase)
      exact internal R row n q deg lower req lowRough B₂ mon irr bd base Q hQ r hr s xs B len mark acceptable
  have hiBR : p≤alphabet mainD 1024 N := firstCap N ▸ hi
  have lowRough : ∀q : ℕ,q.Prime → q≤baseCap N → ¬q∣N :=
    fun q pr h=>rough q pr (h.trans (lo.le.trans hiBR))
  have pQ : p<Q := (hiBR.trans geo.1).trans_lt (fieldPrimeData hQ).2.1
  have pc : N.Coprime p := (prime.coprime_iff_not_dvd.mpr (rough p prime hiBR)).symm
  have req : requests first N 1 p := by
    have cap : 1≤childCap first N := Nat.pow_pos (by decide)
    simp only [requests,profile.2.1,if_true];exact ⟨hi,cap⟩
  letI : Fact p.Prime := ⟨prime⟩
  have price := source n p deg pc req lowRough B₂ mon irr bd base Q hQ r hr pQ xs
    (fun q=>status N base.form rest q.val) good
  exact AuxiliaryExecutedRecursion.source ctx bad prime lo hi price

end AuxiliaryExecutedOriginal
#print axioms AuxiliaryExecutedOriginal.physical
