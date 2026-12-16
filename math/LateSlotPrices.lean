module

public import LateAddressedSlots

@[expose] public section

/-! Astra 6.2. Averaging over the actual five screening reports selects the correctly typed source tape for their returned factors. -/
noncomputable section
namespace LateSlotPrices
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateScreenReports MainPrivateScreenScan MainPrivateScreenRepresented
open LatePrivateReports (reports)
open LateAddressedSlots PrivateVirtualUniform
open PrivateAddressedSlots (BoundedNorm endpointKey)
open PrivateAddressedSlotPrices (screenRisk sourceRisk)
open PrivateWindowPopulations PrivateWindowMinimum
open KalaiClassLaw CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open MainExecutedNormHeight (Supported)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

def defectAt {N a : ℕ} (X : Source N) (state : State a)
    (b : X.Coins state.factors) : Prop :=
  PrivateCheckedPhysicalRow.defect N X.Q X.r a state.factors
    (X.run state.factors b)

structure Prices (k : ℕ) {N : ℕ} (X : Source N) (S : Finset (Reduced N)) : Prop where
  clean : ∀ z∈S,CleanNorm N z.a
  screen : ∀ z∈S,
    prob (fun b : Screen k N => ¬safeAlong (reports k N b) printedOrder (initial z.a z.positive)) ≤ screenRisk N
  source : ∀ a : ℕ,(∃ z∈S,z.a=a) → ∀ s : State a,launchable N s →
    prob (defectAt X s) ≤ sourceRisk N

theorem local_price {k N : ℕ} (X : Source N) {S : Finset (Reduced N)} (pr : Prices k X S)
    (a : BoundedNorm N) (z : Reduced N) (hz : z∈S) (eq : z.a=a.val.val) :
    prob (adverse (k:=k) X a)≤PrivateOriginalRows.failureBudget N := by
  let reportMiss (b : Screen k N) : Prop :=
    ¬safeAlong (reports k N b) printedOrder (initial a.val.val a.property)
  let incomplete (b : SlotBook k X) : Prop :=
    launchable N (endState k a b.1) ∧ defectAt X (endState k a b.1) (b.2 (a,b.1))
  have unsafeBound : prob (fun b : SlotBook k X => reportMiss b.1) ≤ screenRisk N := by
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
    let f (t : Screen k N) (b : SourceBook k X) : Prop :=
      launchable N (endState k a t) ∧ defectAt X (endState k a t) (b (a,t))
    
    have main : ∀ t,prob (f t)≤sourceRisk N := by
      intro t
      by_cases ready : launchable N (endState k a t)
      · have e : f t = (fun b : SourceBook k X => defectAt X (endState k a t) (b (a,t))) := by
          funext b
          simp [f,ready]
        rw [e]
        have select := prob_pi_at
          (A:=fun key : BoundedNorm N × Screen k N =>
            X.Coins (endState k key.1 key.2).factors)
          (a,t) (defectAt X (endState k a t))
        have localPrice := pr.source a.val.val ⟨z,hz,eq⟩ (endState k a t) ready
        exact prob_transfer_le (select.trans_le (prob_transfer_le localPrice))
      · have e : f t = (fun _ : SourceBook k X => False) := by
          funext b
          simp [f,ready]
        rw [e,prob_false]
        unfold sourceRisk
        positivity
    change prob (fun b : SlotBook k X => f b.1 b.2)≤_
    rw [prob_prod f]
    exact (avg_mono main).trans_eq (avg_const (A:=Screen k N) (sourceRisk N))
  exact (prob_or (fun b : SlotBook k X => reportMiss b.1) incomplete).trans
    (add_le_add unsafeBound incompleteBound)

theorem fromReports {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(mask : Mask N) (X : Source N),
    (∀ z∈represented mask,∀ s : State z.a, launchable N s → prob (defectAt X s)≤sourceRisk N) →
    Prices k X (represented mask) := by
  filter_upwards [eventually_covered_norm,LatePrivateReports.jointPrice indexed rh lpp cp models] with N clean numerical
  intro mask X source
  refine ⟨clean mask,?_,?_⟩
  · intro z hz
    let bad := fun t : Screen k N => ¬safeAlong (reports k N t) printedOrder (initial z.a z.positive)
    let E := (univ : Finset (Screen k N)).filter bad
    have h := numerical mask z hz (initial z.a z.positive)
    have price : 2^(128*N.size)*E.card ≤ 20*N.size*Fintype.card (Screen k N) := h
    apply prob_le_card_data bad E
    · intro t; simp only [E,mem_filter,mem_univ,true_and]
    · unfold screenRisk
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α:=Screen k N))) (by positivity)).mpr
      rw [mul_comm]
      exact_mod_cast price
  · rintro _ ⟨z,hz,rfl⟩ s ready
    exact source z hz s ready

end LateSlotPrices
set_option linter.hashCommand false in
#print axioms LateSlotPrices.fromReports
