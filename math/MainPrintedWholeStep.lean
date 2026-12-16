module

public import MainParentChildExchange
public import MainPrintedNumericalOwn

@[expose] public section

/-! Astra 6.2. One whole internal main-field step, with the exact
carry and the direct, intrinsic and child terms on the original tape. -/
noncomputable section
namespace MainPrintedWholeStep
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainLocalCount
open FifthIncomingPublic MainSelectedBand MainNativeBandCalibration MainReciprocalChildSum
open OriginalSignedRootTape MainParentChildExchange
open scoped Classical Topology BigOperators
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      let θ := printedTheta N e
      let J := valid N e θ
      ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let u := originalSampler N large sp
      let f := fieldForm A
      ∀ (bad : (q : ChildPrime N e θ)→MarkFunction q.val Prop)
        (intrinsic : (k : ℕ)→(p : ParentPrime k)→MarkFunction p.val Prop),
      let failed := ∑k∈J,∑p : ParentPrime k,
        letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
        markedMean (q:=p.val) u (M N) f (fun Q r s xs =>
          if fails (e:=e) θ A bad (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0)
      let E := ∑q : ChildPrime N e θ,
        letI : NeZero q.val := ⟨(childData q).1.ne_zero⟩
        (markedMean (q:=q.val) u (M N) f (fun Q r s xs => if bad q Q r s xs then 1 else 0))/(q.val:ℝ)
      let initial := ∑k∈J,∑p : ParentPrime k,
        letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
        MainPrintedDirectFailure.mass u (M N) f (intrinsic k p)
      E+failed≤ initial+(3+2*MainMarkedGridException.constant)*(D N)^(-6*B N)*(1+log ((2^e:ℕ):ℝ))+
       (1+chargeConstant*(D N)^(17135:ℝ))*E+chargeConstant*(D N)^(137:ℝ)*(D N)^(-(7/2:ℝ)*B N) := by
  filter_upwards [MainParentChildExchange.original rh grh,MainPrintedDirectFailure.original rh grh,
    FifthOwnSource.prices] with N exchange debit prices
  intro n e deg elo ehi rough θ J A large sp u f bad intrinsic failed E initial
  have rough' (p : ℕ) (pp : p.Prime) (hp : p≤y N) := rough p pp (hp.trans prices.2.1)
  have joint := exchange n e deg elo ehi rough J (Subset.rfl) A large sp bad intrinsic
  have ownPrice := debit n e deg elo ehi rough' A large sp intrinsic
  let ownCost := ∑k∈J,∑p : ParentPrime k,
      letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
      MainPrintedDirectFailure.mass u (M N) f (MainPrintedDirectFailure.own (e:=e) θ A (intrinsic k p))
  let R := (3+2*MainMarkedGridException.constant)*(D N)^(-6*B N)*(1+log ((2^e:ℕ):ℝ))
  change ownCost≤ initial+R at ownPrice
  let paid := ∑k∈J,∑p : ParentPrime k,
      letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
      markedMean u (M N) f (fun Q r s xs => if own (e:=e) θ A (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0)
  change failed≤paid+chargeConstant*((D N)^(17135:ℝ)*E+(D N)^(137:ℝ)*(D N)^(-(7/2:ℝ)*B N)) at joint
  have eq : paid=ownCost := by
    apply sum_congr rfl
    intro k _hk
    apply sum_congr rfl
    intro p _hp
    letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
    exact MainPrintedDirectFailure.weighted u (M N) f (own (e:=e) θ A (intrinsic k p))
  rw [eq] at joint
  change E+failed≤ initial+R+_+_
  linarith only [joint,ownPrice]
/-- When the remaining intrinsic predicate is the printed numerical
recognition exception, the one-step estimate has no free intrinsic mass. -/
theorem numerical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      let θ := printedTheta N e
      let J := valid N e θ
      ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let u := originalSampler N large sp
      let f := fieldForm A
      ∀bad : (q : ChildPrime N e θ)→MarkFunction q.val Prop,
      let intrinsic := fun (k : ℕ) (p : ParentPrime k) (_ _ : ℕ) (_ : ZMod p.val) (_ : List (Option ℤ)) =>
        NumericalPrimeBands.bad p.val
      let failed := ∑k∈J,∑p : ParentPrime k,
        letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
        markedMean (q:=p.val) u (M N) f (fun Q r s xs =>
          if fails (e:=e) θ A bad (intrinsic k p) Q r s xs then 1/(p.val:ℝ) else 0)
      let E := ∑q : ChildPrime N e θ,
        letI : NeZero q.val := ⟨(childData q).1.ne_zero⟩
        (markedMean (q:=q.val) u (M N) f (fun Q r s xs => if bad q Q r s xs then 1 else 0))/(q.val:ℝ)
      E+failed≤3*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8)+(3+2*MainMarkedGridException.constant)*(D N)^(-6*B N)*(1+log ((2^e:ℕ):ℝ))+
       (1+chargeConstant*(D N)^(17135:ℝ))*E+chargeConstant*(D N)^(137:ℝ)*(D N)^(-(7/2:ℝ)*B N) := by
  filter_upwards [original rh grh,MainPrintedNumericalOwn.original rh grh,FifthOwnSource.prices] with N step num prices
  intro n e deg elo ehi rough θ J A large sp u f bad intrinsic failed E
  have rough' (p : ℕ) (pp : p.Prime) (hp : p≤y N) := rough p pp (hp.trans prices.2.1)
  have main := step n e deg elo ehi rough A large sp bad intrinsic
  have numeric := num n e deg elo ehi rough' A large sp
  exact main.trans (add_le_add_left (add_le_add_left (add_le_add_left numeric _) _) _)

end MainPrintedWholeStep
#print axioms MainPrintedWholeStep.original

#print axioms MainPrintedWholeStep.numerical
