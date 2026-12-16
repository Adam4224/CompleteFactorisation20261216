module

public import LateInternalPhysicalParent
public import LateInternalPhysicalExchangePrice
import all MainParentChildExchange

@[expose] public section

/-! Astra 6.2. One full rounded parent octave contributes its original
marked bad mass plus the priced same-field incidence from every
eligible child prime. -/
noncomputable section
namespace LateInternalPhysicalBandEvent

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainIncoming NativeLateMainSchedule NativeLateMainRootTape
open LateInternalGeometry LateInternalProfile
open FifthIncomingPublic MainSelectedBand
open LateInternalPhysicalDebit LateInternalPhysicalParent LateInternalPhysicalExchange
open LateInternalPhysicalExchangeLaw
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology

set_option maxHeartbeats 9500000
set_option maxRecDepth 22000

open private vectorAdd from MainParentChildExchange

abbrev Parent (P : ℕ) := {p : ℕ // p∈CompleteBandMoment.band P}

instance {P : ℕ} (p : Parent P) : Fact p.val.Prime := ⟨(mem_filter.mp p.property).2⟩
instance {P : ℕ} (p : Parent P) : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩

theorem parentInterval {P : ℕ} (p : Parent P) : P<p.val ∧ p.val≤2*P :=
  mem_Ioc.mp (mem_filter.mp p.property).1

def Parent.incoming {k N e P : ℕ} (p : Parent P) (eligibleAt : eligible k N e)
    (lp : 2^lower k N≤P) (top : 2*P≤2^e) : Incoming k N :=
  ⟨p.val,mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨lp.trans_lt (parentInterval p).1,
      (parentInterval p).2.trans (top.trans (Nat.pow_le_pow_right (by decide) eligibleAt.2))⟩,
      (Fact.out : p.val.Prime)⟩⟩

abbrev Intrinsic := (p : ℕ)→MarkFunction p Prop

def failure {k N n p : ℕ} [NeZero p] (e : ℕ) (large : 64≤N.size) (bad : Bad k N) (intrinsic : Intrinsic)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : MarkFunction p Prop := fun Q r s xs=>
  failed e bad (f Q r) Q r xs p s (own k e Q r large (f Q r) s xs (intrinsic p Q r s xs)) (mean k e Q r large (f Q r) s)

def ownFailure {k N n p : ℕ} [NeZero p] (e : ℕ) (large : 64≤N.size) (intrinsic : Intrinsic)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : MarkFunction p Prop := fun Q r s xs=>
  IsUnit (Q:ZMod N) ∧ own k e Q r large (f Q r) s xs (intrinsic p Q r s xs)

private theorem parentSum (P : ℕ) (g : (p : ℕ)→ZMod p→ℝ) :
    (∑p : Parent P,∑s : ZMod p.val,g p.val s)=
      ∑p∈CompleteBandMoment.band P,∑s∈range p,g p (s:ZMod p) := by
  rw [show (univ : Finset (Parent P))=(CompleteBandMoment.band P).attach
    from univ_eq_attach (CompleteBandMoment.band P)]
  rw [←sum_attach (CompleteBandMoment.band P) (fun p=>∑s∈range p,g p (s:ZMod p))]
  exact sum_congr rfl (fun p _=>(residueSum p.val (g p.val)).symm)

private theorem fieldAddScale {M d : ℕ} (u : Sampler) (A B : ℕ→ℕ→List (Option ℤ)→ℝ)
    (c : ℝ) :
    fieldMean M d u (fun Q r xs=>A Q r xs+c*B Q r xs)=
      fieldMean M d u A+c*fieldMean M d u B := by
  unfold fieldMean
  simp_rw [vectorAdd,vectorScale]
  have s := originalScale M c (fun Q r=>SamplerTransfer.vector u.mean d (B Q r))
  unfold originalMean at s ⊢
  simp only [sum_add_distrib,add_div,s]

/-- The original bad mass of a whole parent octave, including the
quarter-mean clean-candidate test, is bounded by the two actual charges. -/
theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,
    let e:=levelBits k N (j+1)
    ∀[NeZero N],Odd N → Rough N →
    ∀ P : ℕ,2^cut k N e≤P → 2*P≤2^e →
    ∀n,n+2=mainDegree N → ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) → ∀(bad : Bad k N) (intrinsic : Intrinsic),
    let u:=originalSampler k N large
    (∑p : Parent P,markedMean (q:=p.val) u (M N) A.form (fun Q r s xs=>
      if failure e large bad intrinsic A.form Q r s xs then 1/(p.val:ℝ) else 0))≤
      (∑p : Parent P,markedMean (q:=p.val) u (M N) A.form (fun Q r s xs=>
        if ownFailure (k:=k) e large intrinsic A.form Q r s xs then 1/(p.val:ℝ) else 0))+
      (4/constant)*(∑q : Child k N e,((D N)^(23:ℝ)/(q.val:ℝ))*
        (3*markedMean (q:=q.val) u (M N) A.form
          (fun Q r t xs=>if bad q.incoming Q r t xs then 1 else 0)+
          6*sqrt (LateInternalPhysicalExchangePrice.errorRate N))) := by
  filter_upwards [LateInternalPhysicalParent.point late rh grh,
    LateInternalPhysicalExchangePrice.original late rh grh,LateInternalDepths.all late,
    LateInternalGeometry.reserveReady late,LateInternalGuard.cutoff]
    with N parents price depth geom splitCut
  intro j e nz odd rough P bot top n dn b irr mon bd A large env bad intrinsic u
  let f := A.form
  let L (Q r : ℕ) (xs : List (Option ℤ)) :=
    ∑p : Parent P,∑s : ZMod p.val,if marked Q r (f Q r) s xs then
      if failure e large bad intrinsic f Q r s xs then 1/(p.val:ℝ) else 0 else 0
  let O (Q r : ℕ) (xs : List (Option ℤ)) :=
    ∑p : Parent P,∑s : ZMod p.val,if marked Q r (f Q r) s xs then
      if ownFailure (k:=k) e large intrinsic f Q r s xs then 1/(p.val:ℝ) else 0 else 0
  let C := fun Q r xs=>parentTotal e P bad (f Q r) Q r xs
  have ee : eligible k N e := depth j
  have pc : 2^lower k N≤P :=
    (Nat.pow_le_pow_right (by decide) (stepDrop late geom.1 ee.1 geom.2.1).1).trans bot
  have rough' : ∀q : ℕ,q.Prime → q≤y N → ¬q∣N := fun q qp qt=>rough q qp (qt.trans splitCut)
  have point (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (xs : List (Option ℤ)) (len : xs.length=n+2) :
      L Q r xs≤O Q r xs+(4/constant)*C Q r xs := by
    have term (p : Parent P) (s : ZMod p.val) :
        (if marked Q r (f Q r) s xs then
          if failure e large bad intrinsic f Q r s xs then 1/(p.val:ℝ) else 0 else 0)≤
        (if marked Q r (f Q r) s xs then
          if ownFailure (k:=k) e large intrinsic f Q r s xs then 1/(p.val:ℝ) else 0 else 0)+
        (4/constant)*(if IsUnit (Q:ZMod N) ∧ marked Q r (f Q r) s xs then
          LateInternalPhysicalIncidence.coefficient k N e p.val*debt e bad (f Q r) Q r xs p.val s else 0) := by
      let q := p.incoming ee pc top
      have bound : q.val≤2^e := (parentInterval p).2.trans top
      have h := parents e ee n dn q bound rough' irr mon bd A large bad Q hQ r hr s xs len (intrinsic p.val Q r s xs)
      by_cases mark : marked Q r (f Q r) s xs
      · by_cases uq : IsUnit (Q:ZMod N) <;>
        by_cases og : own k e Q r large (A.form Q r) s xs (intrinsic p.val Q r s xs) <;>
        by_cases cg : ((clean e bad (A.form Q r) Q r xs p.val s).card:ℝ)<
          mean k e Q r large (A.form Q r) s/4
        all_goals
          simpa only [if_pos mark,failure,failed,ownFailure,f,mark,q,Parent.incoming,uq,og,cg,
            and_true,true_and,and_false,false_and,true_or,false_or,or_true,or_false,if_true,if_false] using h
      · simp only [if_neg mark,mark,and_false,if_false,mul_zero,add_zero,le_rfl]
    have sum := sum_le_sum (s:=(univ : Finset (Parent P))) (fun p _=>
      sum_le_sum (s:=(univ : Finset (ZMod p.val))) (fun s _=>term p s))
    simp_rw [sum_add_distrib,←mul_sum] at sum
    have cEq : C Q r xs=(∑p : Parent P,∑s : ZMod p.val,
      if IsUnit (Q:ZMod N) ∧ marked Q r (f Q r) s xs then
        LateInternalPhysicalIncidence.coefficient k N e p.val*debt e bad (f Q r) Q r xs p.val s else 0) := by
      let G (p : ℕ) (s : ZMod p) :=
        if IsUnit (Q:ZMod N) ∧ marked Q r (f Q r) s xs then
          LateInternalPhysicalIncidence.coefficient k N e p*debt e bad (f Q r) Q r xs p s else 0
      have lhs : C Q r xs=∑p∈CompleteBandMoment.band P,∑s∈range p,G p (s:ZMod p) := by
        dsimp only [C,parentTotal]
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro s _
        by_cases sel : IsUnit (Q:ZMod N) ∧ marked Q r (f Q r) (s:ZMod p) xs
        · simp only [G,if_pos sel]
        · simp only [G,if_neg sel]
      rw [lhs,←parentSum P G]
    rw [cEq]
    exact sum
  have t := fieldMono u L (fun Q r xs=>O Q r xs+(4/constant)*C Q r xs) point
  rw [fieldAddScale] at t
  have leq : fieldMean (M N) (n+2) u L=
      ∑p : Parent P,markedMean (q:=p.val) u (M N) f (fun Q r s xs=>
        if failure e large bad intrinsic f Q r s xs then 1/(p.val:ℝ) else 0) := by
    simp_rw [fieldMean,L,vectorSum (univ : Finset (Parent P))]
    rw [originalSum]
    rfl
  have oeq : fieldMean (M N) (n+2) u O=
      ∑p : Parent P,markedMean (q:=p.val) u (M N) f (fun Q r s xs=>
        if ownFailure (k:=k) e large intrinsic f Q r s xs then 1/(p.val:ℝ) else 0) := by
    simp_rw [fieldMean,O,vectorSum (univ : Finset (Parent P))]
    rw [originalSum]
    rfl
  rw [leq,oeq] at t
  exact t.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (price j odd rough P bot top n dn irr mon bd A large env bad)
    (div_nonneg (by norm_num) constantPos.le)) _)

end LateInternalPhysicalBandEvent
