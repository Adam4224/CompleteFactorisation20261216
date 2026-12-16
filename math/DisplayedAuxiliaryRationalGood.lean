module

public import DisplayedAuxiliaryGoodThird
public import AuxiliaryRationalCellCap
public import PhysicalDisplayedAuxiliaryHalf
import all AuxiliaryPrintedNativeMoments
import all NativeAuxiliaryAcceptedTail

@[expose] public section

/-! Astra 6.2. Original and accepted realized half-tail bounds for the
displayed auxiliary rows, with zero realized means counted as failure. -/
noncomputable section
namespace DisplayedAuxiliaryRationalGood
open PhysicalDisplayedAuxiliaryHalf (failure)
open AuxiliaryCompletedLaw (observed)
open PhysicalAuxiliaryCountLaw (tape completed)
open FifthOwnRationalPopulation (mesh)
open private admissibleLabel from AuxiliaryPrintedNativeMoments
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySignedScales AuxiliaryDividedAnchors
open OriginalMainCalibration PhysicalPointTest AuxiliaryFiniteTransfer
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (hits weight lowerConstant lowerConstant_pos)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open NativeAuxiliaryAcceptedInputs NativeAuxiliaryAcceptedGuards PhysicalAcceptedMoments
open FiniteExpectation OriginalFieldLaw
open scoped Classical Topology BigOperators
open private localShift readThird from NativeAuxiliaryAcceptedTail
set_option maxHeartbeats 13500000
set_option maxRecDepth 21000

def Result (R : Row) (ω : ℝ) (ω0 : 0<ω) (L : ℝ) (N : ℕ) : Prop :=
    ∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form

    let m:=ref R N q p
    let V:=alphabet d (value R.width) N
    let y:=alphabet mainD a N
    ∀Q∈fieldPrimes M,∀t∈labels q M Q,IsUnit (Q:ZMod N) →
    m/2≤count q p y M V Q t → count q p y M V Q t≤L*m →
    (∀i∈Finset.range (mesh N),∀u∈Finset.range (mesh N),
      AuxiliaryGridMoment.cellSize q p y (mesh N) M V Q i u t≤L*m/(mesh N:ℝ)^2) →
    ∀jp : 0<N.size,
      let P:=tape (Q:=Q) (r:=t.1) N jp (f Q t.1) t.2
      let A:=accept (N:=N) Q t.1 (f Q t.1)
      let K:=conditioned P A
      let X:=fun xs=>if IsUnit (Q:ZMod N) then observed (hits R N p f o.ask Q t.1 t.2) (completed xs) else 0
      0<P.mean X ∧ 0<K.mean X ∧
      P.prob (failure P X)≤(D N)^(-3*B N) ∧ K.prob (failure K X)≤(D N)^(-3*B N)

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop,Result R ω ω0 L N := by
  let C:=max 1 (max L (13*L^2))
  have c1 : 1≤C:=le_max_left _ _
  filter_upwards [DisplayedAuxiliaryGoodThird.original rh grh row ω ω0 C c1,NativeAuxiliaryAcceptedAll.fixed rh grh row ω ω0,
    labelData rh grh row ω ω0,AuxiliaryActualBudget.trueReference rh row,NativeAuxiliaryAcceptedAll.prices ω,
    fibreLoss row 4 (by norm_num),requestCaps row,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    FifthOwnRationalPopulation.meshRanges,geometry] with N third accepted supported mLower price setup caps qmin grid geom
  intro nz odd rough n q p inst deg pp tag pc kind req small b mon irr bd base o M f m V y Q hQ t ht unit enough nodes cells jp
  simp only [if_pos unit]
  let P:=tape (Q:=Q) (r:=t.1) N jp (f Q t.1) t.2
  let A:=accept (N:=N) Q t.1 (f Q t.1)
  let K:=conditioned P A
  let Z:=hits (q:=q) R N p f o.ask Q t.1 t.2
  let X:=fun xs=>observed Z (completed xs)
  have mpos : 0<m := (exp_pos _).trans_le (mLower q p pp kind req)
  have ha : t.1∈offsets M:=(mem_product.mp (mem_filter.mp ht).1).1
  have posJ : 0<mesh N := (by decide : 0<2).trans_le grid.1
  have pairs:=AuxiliaryRationalCellCap.pairs (N:=N) (p:=p) pp hQ t ha (Nat.pow_pos (by decide)) posJ cells
  have cap1 : L≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have cap2 : 13*L^2≤C:=(le_max_right _ _).trans (le_max_right _ _)
  have hi:=third n q p deg pp tag pc kind req small b mon irr bd base o Q hQ t ht enough
    (nodes.trans (mul_le_mul_of_nonneg_right cap1 mpos.le))
    (pairs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cap2 (sq_nonneg m)) (Nat.cast_nonneg _)))
  have data:=supported n q p deg pp tag kind req small b mon irr bd base o Q hQ t ht
  have low : (lowerConstant*exp (-H N))*count q p y M V Q t≤P.mean X :=
    data.2.2.2.trans_eq (readMean jp (f Q t.1) t.2 data.1 Z).symm
  have xp : 0<P.mean X := (mul_pos (mul_pos lowerConstant_pos (exp_pos _)) ((half_pos mpos).trans_le enough)).trans_le low
  have smallTail : P.prob (fun x=>P.mean X/3< |X x-P.mean X|)≤(D N)^(-3*B N)/2 :=
    (readThird jp (f Q t.1) t.2 data.1 Z).le.trans hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,after⟩:=accepted odd rough n q p deg pp tag pc kind req small b mon irr bd base o
  have shift : |K.mean X-P.mean X|≤P.mean X/9 := (after Q hQ t ht unit).2
  have kp : 0<K.mean X := by linarith only [(abs_le.mp shift).1,xp]
  have adm := admissibleLabel (kind.imp_right And.left) ht
  have qtype : q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q t.1 t.2 := by
    rcases kind with h|⟨prime,lim⟩
    · exact Or.inl h
    · exact Or.inr ⟨prime,qmin.trans_le lim,adm.resolve_left prime.ne_one⟩
  have guard:=setup odd rough deg base hQ ha unit (caps q p (NeZero.pos q) pp req).2.1 t.2 qtype jp
  let δ:=exp (-(4*H N))
  have d0 : 0≤δ:=(exp_pos _).le
  have d1 : 72*δ≤1/2:=price.1
  have keep : 1/2≤P.prob A := by
    change 1-P.prob A≤2*δ at guard
    linarith only [guard,d0,d1]
  have bound:= (localShift P A X shift).trans smallTail
  let F:=fun x=>K.mean X/2 < |X x-K.mean X|
  have f0 : 0≤K.prob F := K.mean_nonneg (f:=fun xs=>if F xs then 1 else 0) (fun xs _=>by split <;> norm_num)
  have lo:=mul_le_mul_of_nonneg_right keep f0
  have tgt : 0≤(D N)^(-3*B N):=rpow_nonneg (zero_le_one.trans geom.1) _
  change 0<P.mean X ∧ 0<K.mean X ∧ P.prob (failure P X)≤_ ∧ K.prob (failure K X)≤_
  refine ⟨xp,kp,?_,?_⟩
  · refine (P.prob_mono ?_).trans (smallTail.trans (by linarith only [tgt]))
    intro xs _ bad
    have h:=bad.resolve_left xp.ne'
    linarith only [h,xp]
  · change P.prob A*K.prob F≤(D N)^(-3*B N)/2 at bound
    have eq : failure K X=F := by funext xs;simp [PhysicalDisplayedAuxiliaryHalf.failure,F,kp.ne']
    rw [eq]
    linarith only [lo,bound]

theorem allRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀R∈table,Result R ω ω0 L N := by
  let rows:=table.toFinset
  have each : ∀R : rows,∀ᶠ N : ℕ in atTop,Result R.val ω ω0 L N :=
    fun R=>fixed rh grh (List.mem_toFinset.mp R.property) ω ω0 L
  filter_upwards [eventually_all.mpr each] with N all
  exact fun R h=>all ⟨R,List.mem_toFinset.mpr h⟩

end DisplayedAuxiliaryRationalGood
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryRationalGood.allRows
