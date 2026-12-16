module

public import AuxiliaryExecutedFrameGate
public import AuxiliaryExecutedTree
public import AuxiliaryCellSearch

@[expose] public section

/-! Astra 6.2. The printed source and internal rank domains have the
actual three counter prices before attaching their different tape types. -/
noncomputable section
namespace AuxiliaryExecutedCellPrice
open Filter Finset Real FifthIncoming FifthIncomingPublic FifthPrintedStoppedSource
open ActualFieldDegree AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryTwentyReferences
open AuxiliaryExecutedFrame AuxiliaryExecutedTree
open AuxiliaryCleanTape (Status)
open AuxiliaryDividedAnchors (exponent)
open FifthChildRationalPopulation (rawBox rankSpace)
open MainParentChildIncidences (tapeForm)
open scoped Classical Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

structure Price (N : ℕ) (D P Z K : Finset Point) : Prop where
  rationalRaw : P⊆D
  ordinaryRational : Z⊆P
  cleanOrdinary : K⊆Z
  invocation : P.card≤4*AuxiliaryStoppedQuota.inverse N*K.card
  candidate : Z.card≤16*K.card
  raw : rankSpace D.card≤256*AuxiliaryStoppedQuota.inverse N*K.card

private theorem realRank {q M V Q r : ℕ} (qp : 0<q) {s : ZMod q} {v : Point}
    (hv : v∈rawBox q M V Q r s) (prim : v.1.Coprime v.2) :
    (rankSpace (rawBox q M V Q r s).card:ℝ)≤4*((V:ℝ)^2/(q:ℝ))+2 := by
  have b := AuxiliaryRawRank.rankBound qp s hv prim
  have left : (rankSpace (rawBox q M V Q r s).card:ℝ)≤4*(((V^2)/q:ℕ):ℝ)+2 := by exact_mod_cast b
  refine left.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  have h := (Nat.cast_div_le (α:=ℝ) (m:=V^2) (n:=q))
  exact h.trans_eq (by push_cast; rfl)

theorem source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ) [Fact p.Prime],n+2=degree d N →
    N.Coprime p → requests AuxiliaryPrintedFieldSupply.first N 1 p →
    (∀l : ℕ,l.Prime → l≤baseCap N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) B₂),∀Q∈fieldPrimes (height d N),∀r∈offsets (height d N),p<Q →
    let R := AuxiliaryPrintedFieldSupply.first
    let m := Mode.source p
    ∀xs : List (Option ℤ),∀bad : Status R N,
    ¬AuxiliaryCleanSource.failed R N p base.form bad Q r xs →
    Price N (searchDomain N Q r R m)
      (m.rationalSet (baseCap N) (height d N) (width R N) Q r)
      (m.ordinarySet (tapeForm Q r (base.form Q r) xs) (childCap R N) (baseCap N) (height d N) (width R N) Q r)
      (AuxiliaryCleanSource.clean R N p base.form bad Q r xs) := by
  have row := AuxiliaryPrintedFieldSupply.profile.1
  filter_upwards [AuxiliaryCellSearch.actual rh grh row,
    AuxiliarySearchCalibration.ordinaryMean rh grh row] with N priced mean
  intro n p fact deg cop req rough B₂ mon irr bd base Q hQ r hr pQ R m xs bad good
  have pr : p.Prime := Fact.out
  have b := mean n 1 p deg pr.pos cop (Or.inl rfl) req rough B₂ mon irr bd base
  have nd : ¬AuxiliaryCleanSource.deficiency R N p Q r := fun z=>good (Or.inl (Or.inl z))
  let P := m.rationalSet (baseCap N) (height d N) (width R N) Q r
  let Z := m.ordinarySet (tapeForm Q r (base.form Q r) xs) (childCap R N) (baseCap N) (height d N) (width R N) Q r
  let K := AuxiliaryCleanSource.clean R N p base.form bad Q r xs
  let D := searchDomain N Q r R m
  have enough : AuxiliaryTwentyReferences.ref R N 1 p/2≤(P.card:ℝ) := le_of_not_gt nd
  have mu : 0<AuxiliaryCleanSource.μ R N p base.form Q r :=
    (mul_pos AuxiliarySearchCalibration.meanFloorConstant_pos ((exp_pos _).trans_le b.1)).trans_le
      (b.2 Q hQ r hr 0 (Or.inl rfl) enough)
  obtain ⟨_,raw,zp,kz,lower,upper⟩ := AuxiliaryLiteralSearchSets.source base.form bad xs hQ hr pQ mu good
  have pn : P.Nonempty := (card_pos.mp (Nat.cast_pos.mp ((div_pos mu (by norm_num)).trans_le lower))).mono (kz.trans zp)
  obtain ⟨v,hv⟩ := pn
  have phys := AuxiliaryTaggedPoints.physical (0:ZMod 1) pr.pos hQ hr hv
  have bound := realRank pr.pos (raw hv) (mem_filter.mp phys).2.2.2.2.2.1
  have numeric := priced n 1 p deg pr.pos cop (Or.inl rfl) req rough B₂ mon irr bd base
    Q hQ r hr 0 (Or.inl rfl) enough D Z K lower upper (by simpa only [Nat.cast_one,mul_one] using! bound)
  exact ⟨raw,zp,kz,numeric.1,numeric.2.1,numeric.2.2⟩

theorem internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(n q : ℕ) [Fact q.Prime],n+2=degree d N →
    baseCap N≤q → requests R N q 1 →
    (∀l : ℕ,l.Prime → l≤baseCap N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) B₂),∀Q∈fieldPrimes (height d N),∀r∈offsets (height d N),
    ∀(s : ZMod q) (xs : List (Option ℤ)) (bad : Status R N),
    xs.length=n+2 → marked Q r (base.form Q r) s xs →
    ¬AuxiliaryCleanInternal.failed R N base.form bad Q r s xs →
    let m := Mode.internal q s
    Price N (searchDomain N Q r R m)
      (m.rationalSet (baseCap N) (height d N) (width R N) Q r)
      (m.ordinarySet (tapeForm Q r (base.form Q r) xs) (childCap R N) (baseCap N) (height d N) (width R N) Q r)
      (AuxiliaryCleanInternal.clean R N base.form bad Q r s xs) := by
  filter_upwards [AuxiliaryCellSearch.actual rh grh row,AuxiliarySearchCalibration.ordinaryMean rh grh row]
    with N priced mean
  intro n q fact deg qlo req rough B₂ mon irr bd base Q hQ r hr s xs bad len mark good m
  let P := m.rationalSet (baseCap N) (height d N) (width R N) Q r
  let Z := m.ordinarySet (tapeForm Q r (base.form Q r) xs) (childCap R N) (baseCap N) (height d N) (width R N) Q r
  let K := AuxiliaryCleanInternal.clean R N base.form bad Q r s xs
  let D := searchDomain N Q r R m
  have pr : q.Prime := Fact.out
  letI : NeZero q := ⟨pr.ne_zero⟩
  obtain ⟨enough,raw,zp,kz,lower,upper⟩ :=
    AuxiliaryLiteralSearchSets.internal base.form bad s xs hQ hr len mark good
  have b := mean n q 1 deg (by decide) (Nat.coprime_one_right _) (Or.inr ⟨pr,qlo⟩) req rough B₂ mon irr bd base
  have mu : 0<AuxiliaryCleanInternal.μ R N base.form Q r s :=
    (mul_pos AuxiliarySearchCalibration.meanFloorConstant_pos ((exp_pos _).trans_le b.1)).trans_le
      (b.2 Q hQ r hr s (Or.inr mark.1) enough)
  have pn : P.Nonempty := (card_pos.mp (Nat.cast_pos.mp ((div_pos mu (by norm_num)).trans_le lower))).mono (kz.trans zp)
  obtain ⟨v,hv⟩ := pn
  have phys := AuxiliaryTaggedPoints.physical s (by decide) hQ hr hv
  have bound := realRank pr.pos (raw hv) (mem_filter.mp phys).2.2.2.2.2.1
  have numeric := priced n q 1 deg (by decide) (Nat.coprime_one_right _) (Or.inr ⟨pr,qlo⟩) req rough B₂ mon irr bd base
    Q hQ r hr s (Or.inr mark.1) enough D Z K lower upper (by simpa only [Nat.cast_one,one_mul] using! bound)
  exact ⟨raw,zp,kz,numeric.1,numeric.2.1,numeric.2.2⟩

theorem stopped {N n Q r : ℕ} (R : Row) (m : Mode) (F : FieldIncidences.Form n) (bad : ℤ)
    (K : Finset Point) {C : Type} [Fintype C]
    (descend : (q : ℕ)→ZMod q→C→MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word)
    (pos : 0<N) (b : 8≤baseCap N) (valid : m.valid (baseCap N))
    (hQ : Q∈fieldPrimes (height d N)) (hr : r∈offsets (height d N))
    (rBudget : AuxiliaryExecutedFrameGate.Numeric N (baseCap N))
    (aBudget : AuxiliaryExecutedFrameGate.Numeric N (childCap R N))
    (argumentCap : ∀v∈K,AuxiliaryExecutedArguments.rational m.tag Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic m.parent F v≤N^3)
    (next : AuxiliaryExecutedFrameGate.NextPrice N R m F bad K descend) :
    let V := width R N
    let M := height d N
    let D := searchDomain N Q r R m
    let P := m.rationalSet (baseCap N) M V Q r
    let Z := m.ordinarySet F (childCap R N) (baseCap N) M V Q r
    Price N D P Z K →
    MainInternalDepthFirst.budgetScale N*
      ((univ : Finset (FrameTape N R D C)).filter
        (fun u=>(AuxiliaryExecutedFrame.run N R m Q r D F bad descend u).failedFlag=true)).card≤
        Fintype.card (FrameTape N R D C) := by
  intro V M D P Z price
  have law := AuxiliaryExecutedFrameGate.actual N R m F bad Q r K descend pos b valid hQ hr rBudget aBudget
    argumentCap next (price.cleanOrdinary.trans price.ordinaryRational) price.cleanOrdinary
  simp only [AuxiliaryExecutedFrame.run,restoreFlag]
  let inverse := AuxiliaryStoppedQuota.inverse N
  exact RoutedSourceTransaction.abortCardWithRanks (code N R m Q r D F bad descend)
    law.rankWins price.rationalRaw price.ordinaryRational price.cleanOrdinary
    inverse (tapeInverse N) (Nat.pow_pos (by decide)) (by rw [tapeInverse_eq]; exact Nat.pow_pos (by decide))
    price.invocation price.candidate (by rw [tapeInverse_eq]; exact price.raw) ()

end AuxiliaryExecutedCellPrice
#print axioms AuxiliaryExecutedCellPrice.source
#print axioms AuxiliaryExecutedCellPrice.internal
#print axioms AuxiliaryExecutedCellPrice.stopped
