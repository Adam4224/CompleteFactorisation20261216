module

public import PrivateAddressedSlots
public import PrivateRawFailureBudget

@[expose] public section

/-! Astra 6.2. Price the intrinsic five reports and the verified
source-list transaction at the very list selected by those reports. -/
noncomputable section
namespace PrivateAddressedSlotPrices
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateScreenReports MainPrivateScreenScan MainPrivateScreenRepresented
open PrivateExecutedScreenTape (reports)
open PrivateAddressedSlots PrivateVirtualUniform
open PrivateWindowPopulations PrivateWindowMinimum
open KalaiClassLaw CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open MainExecutedNormHeight (Supported)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

def screenRisk (N : ℕ) : ℝ := (20*(N.size:ℝ))/2^(128*N.size)
def sourceRisk (N : ℕ) : ℝ := 1/(16*2^(N.size:ℕ))

def defectAt {N a : ℕ} (X : Context N) (state : State a)
    (b : RoutedPrivateFactorSearch.RowTape N X.Q X.r X.reserve state.factors) : Prop :=
  PrivateCheckedPhysicalRow.defect N X.Q X.r a state.factors
    (RoutedPrivateFactorSearch.run N X.level X.fieldData X.Q X.r X.coefficients X.bad X.reserve state.factors b)

structure Prices {N : ℕ} (X : Context N) (S : Finset (Reduced N)) : Prop where
  clean : ∀ z∈S,CleanNorm N z.a
  screen : ∀ z∈S,
    prob (fun b : Screen N => ¬safeAlong (reports N b) printedOrder (initial z.a z.positive)) ≤ screenRisk N
  source : ∀ a : ℕ,(∃ z∈S,z.a=a) → ∀ s : State a,launchable N s →
    prob (defectAt X s) ≤ sourceRisk N

theorem local_price {N : ℕ} (X : Context N) {S : Finset (Reduced N)} (pr : Prices X S)
    (a : BoundedNorm N) (z : Reduced N) (hz : z∈S) (eq : z.a=a.val.val) :
    prob (adverse X a)≤PrivateOriginalRows.failureBudget N := by
  let reportMiss (b : Screen N) : Prop :=
    ¬safeAlong (reports N b) printedOrder (initial a.val.val a.property)
  let incomplete (b : SlotBook X) : Prop :=
    launchable N (endState a b.1) ∧ defectAt X (endState a b.1) (b.2 (a,b.1))
  have unsafeBound : prob (fun b : SlotBook X => reportMiss b.1) ≤ screenRisk N := by
    rw [prob_fst reportMiss]
    have h := pr.screen z hz
    dsimp only [reportMiss]
    cases a with
    | mk a ha =>
      cases a with
      | mk k hk =>
        change z.a=k at eq
        subst k
        exact h
  have incompleteBound : prob incomplete≤sourceRisk N := by
    let f (t : Screen N) (b : SourceBook X) : Prop :=
      launchable N (endState a t) ∧ defectAt X (endState a t) (b (a,t))
    letI (k : BoundedNorm N × Screen N) :
        Nonempty (RoutedPrivateFactorSearch.RowTape N X.Q X.r X.reserve (endState k.1 k.2).factors) :=
      Fintype.card_pos_iff.mp (PrivatePhysicalRow.rowCoinsPositive N X.Q X.r X.reserve _)
    have main : ∀ t,prob (f t)≤sourceRisk N := by
      intro t
      by_cases ready : launchable N (endState a t)
      · have e : f t = (fun b : SourceBook X => defectAt X (endState a t) (b (a,t))) := by
          funext b
          simp [f,ready]
        rw [e]
        have select := prob_pi_at
          (A:=fun key : BoundedNorm N × Screen N =>
            RoutedPrivateFactorSearch.RowTape N X.Q X.r X.reserve (endState key.1 key.2).factors)
          (a,t) (defectAt X (endState a t))
        have localPrice := pr.source a.val.val ⟨z,hz,eq⟩ (endState a t) ready
        exact prob_transfer_le (select.trans_le (prob_transfer_le localPrice))
      · have e : f t = (fun _ : SourceBook X => False) := by
          funext b
          simp [f,ready]
        rw [e,prob_false]
        unfold sourceRisk
        positivity
    change prob (fun b : SlotBook X => f b.1 b.2)≤_
    rw [prob_prod f]
    exact (avg_mono main).trans_eq (avg_const (A:=Screen N) (sourceRisk N))
  exact (prob_or (fun b : SlotBook X => reportMiss b.1) incomplete).trans
    (add_le_add unsafeBound incompleteBound)

theorem physical_prices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : PublishedTriples c)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ} [NeZero N] (degree : n+2=mainDegree N),
      0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
      ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
      let A := asInternal degree mo ir bd base
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
      ∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs → ∀ bad : ℤ,
      Prices ⟨n,A,Q,r,xs,bad,reserve⟩
        (represented (MainFivePrivateClasses.mask A base.form Q r xs)) := by
  filter_upwards [eventually_covered_norm,PrivateExecutedScreenTape.numericalFailure rh lpp cp models,
    RoutedPrivateFactorSearch.completed rh grh lpp cp models reserve positive,
    PrivatePhysicalProduct.returned] with N clean numerical source verified
  intro n nz degree Npos composite rough b mo ir bd base A Q hQ r hr unit xs len supported bad
  let mask := MainFivePrivateClasses.mask A base.form Q r xs
  constructor
  · exact clean mask
  · intro z hz
    have h := numerical mask z hz (initial z.a z.positive)
    apply prob_le_card_data _ (PrivateExecutedScreenTape.unsafeTapes (N:=N) (initial z.a z.positive))
    · intro t
      simp only [PrivateExecutedScreenTape.unsafeTapes,mem_filter,mem_univ,true_and]
    · unfold screenRisk
      apply (div_le_div_iff₀ (by exact_mod_cast PrivateExecutedScreenTape.coinPositive N) (by positivity)).mpr
      rw [mul_comm]
      exact_mod_cast h
  · rintro a ⟨z,hz,rfl⟩ s ready
    let X : Context N := ⟨n,A,Q,r,xs,bad,reserve⟩
    let T := RoutedPrivateFactorSearch.RowTape N Q r reserve s.factors
    let orig := RoutedPrivateFactorSearch.run N n A Q r xs bad reserve s.factors
    have agree (t : T) : defectAt X s t ↔ (orig t).failedFlag=true := by
      change PrivateCheckedPhysicalRow.defect N Q r z.a s.factors (orig t) ↔ (orig t).failedFlag=true
      cases eq : orig t with
      | failed => simp [PrivateCheckedPhysicalRow.defect,MainInternalChildLoop.Outcome.failedFlag]
      | factor d proper => simp [PrivateCheckedPhysicalRow.defect,MainInternalChildLoop.Outcome.failedFlag]
      | row ws =>
        have ok := verified n A rough Q hQ r hr unit xs z.a s ready bad reserve t ws eq
        simp [PrivateCheckedPhysicalRow.defect,MainInternalChildLoop.Outcome.failedFlag,ok]
    have h := source degree Npos composite rough b mo ir bd base Q hQ r hr xs len supported z hz s ready bad
    change (16*2^N.size)*((univ : Finset T).filter (fun t=>(orig t).failedFlag=true)).card≤Fintype.card T at h
    change prob (defectAt X s) ≤ _
    have same : defectAt X s = (fun t : T => (orig t).failedFlag=true) := funext (fun t => propext (agree t))
    let p : T→Prop := fun t => (orig t).failedFlag=true
    let concrete : Finset T := @Finset.filter T p
      (fun t => instDecidableEqBool (orig t).failedFlag true) univ
    have h' : (16*2^N.size)*concrete.card≤Fintype.card T := h
    rw [same]
    apply prob_le_card_data _ concrete
    · intro t
      simp only [concrete,mem_filter,mem_univ,true_and,p]
    · unfold sourceRisk
      apply (div_le_div_iff₀ (by exact_mod_cast PrivatePhysicalRow.rowCoinsPositive N Q r reserve s.factors)
        (by positivity)).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast h'

end PrivateAddressedSlotPrices
