module

public import MainInternalChildLoop

@[expose] public section

/-! Astra 6.2. Pay a failed depth-first continuation on its own fresh
coordinates before passing the completed-candidate odds to the counters. -/
noncomputable section
namespace MainInternalCompletedGates
open Finset BigOperators FifthPrintedStoppedSource
open FifthPrintedGateWiring (TreeResult Report accepts globalFactor incompleteTrees)
open FifthOwnRawSearch (ranks rankHit)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

private theorem paddedIncomplete {A C : Type*} [Fintype A] [Fintype C] {x : ℕ}
    (N y : ℕ) (rec : A→TreeResult x) :
    (incompleteTrees N y (fun j : A×C=>rec j.1)).card =
      (incompleteTrees N y rec).card*Fintype.card C := by
  have eq : incompleteTrees N y (fun j : A×C=>rec j.1) = incompleteTrees N y rec ×ˢ univ := by
    ext j
    simp only [incompleteTrees,mem_filter,mem_product,mem_univ,true_and,and_true]
  rw [eq,card_product,card_univ]

theorem completeRanks {H GR GA C : Type*} [Fintype GR] [Fintype GA] [Fintype C]
    (D R Z K : Finset Point) (N y Y : ℕ) (a b : Point→ℕ)
    (rational : H→Point→GR→Report) (algebraic : H→Point→GR→GA→Report)
    (children : H→Point→GR→GA→C→Bool)
    (childBudget : ∀k v g j,v∈K → accepts Y (b v) (algebraic k v g j).factors →
      16*((univ : Finset C).filter (fun z=>children k v g j z=false)).card≤Fintype.card C) :
    let arep:=fun k v g (u : GA×C)=>algebraic k v g u.1
    let finish:=fun k v g (u : GA×C)=>children k v g u.1 u.2
    let call:=MainRoutedGate.rankCall D N y Y a b rational arep finish
    Gates D R Z K (observe N D K call) → RankWins D R Z K (observe N D ∅ call) := by
  intro arep finish call boundary
  refine ⟨boundary.invoked,boundary.verified,boundary.inOrder,?_⟩
  intro k t tk
  obtain ⟨v,hK,decode⟩ := (mem_filter.mp tk).2
  obtain ⟨badR,badA,rPrice,aPrice,recognized⟩ := boundary.recognition k t tk
  let Fail (g : GR) (j : GA) := if accepts Y (b v) (algebraic k v g j).factors then
    (univ : Finset C).filter (fun z=>children k v g j z=false) else ∅
  let BadChild := (univ : Finset (GR×(GA×C))).filter (fun u=>u.2.2∈Fail u.1 u.2.1)
  have price (g : GR) (j : GA) : 16*(Fail g j).card≤Fintype.card C := by
    dsimp only [Fail]
    split
    · exact childBudget k v g j hK ‹_›
    · simp
  have bCard : BadChild.card=∑g : GR,∑j : GA,(Fail g j).card := by
    dsimp only [BadChild]
    have outer := MainInternalChildLoop.cardByFibre (C:=GR) (T:=GA×C) (fun g u=>u.2∈Fail g u.1)
    refine Eq.trans ?_ (outer.trans ?_)
    · congr 1
      ext u
      simp only [mem_filter,mem_univ,true_and]
    · apply sum_congr rfl
      intro g _
      have hc := MainInternalChildLoop.cardByFibre (C:=GA) (T:=C) (fun j z=>z∈Fail g j)
      refine Eq.trans ?_ (hc.trans ?_)
      · congr 1
      · apply sum_congr rfl
        intro j _
        congr 1
        ext u
        simp only [mem_filter,mem_univ,true_and]
  have bPrice : 16*BadChild.card≤Fintype.card (GR×(GA×C)) := by
    rw [bCard,mul_sum,Fintype.card_prod,Fintype.card_prod]
    have each (g : GR) : 16*∑j : GA,(Fail g j).card≤Fintype.card GA*Fintype.card C := by
      rw [mul_sum]
      exact (sum_le_sum (s:=univ) (fun j _=>price g j)).trans_eq (by simp)
    exact (sum_le_sum (s:=univ) (fun g _=>each g)).trans_eq (by simp)
  let W := (univ : Finset (GR×(GA×C))).filter (fun u=>(observe N D ∅ call k (t,u)).win=true)
  have all : (univ : Finset (GR×(GA×C)))⊆W∪badR∪badA∪BadChild := by
    intro u _
    by_cases r : u∈badR
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ r))
    by_cases al : u∈badA
    · exact mem_union_left _ (mem_union_right _ al)
    have win := recognized u r al
    rcases (observeWin N D K call k (t,u)).mp win with factor|⟨verified,_⟩
    · have won := (observeWin N D ∅ call k (t,u)).mpr (Or.inl factor)
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,won⟩)))
    have reports := MainRoutedGate.rankVerified D N y Y a b rational arep finish k (t,u) v decode verified
    cases c : children k v u.1 u.2.1 u.2.2
    · have paid := reports.2.1
      change accepts Y (b v) (algebraic k v u.1 u.2.1).factors at paid
      apply mem_union_right
      simp only [BadChild,Fail,if_pos paid,mem_filter,mem_univ,true_and,c]
    · have done : (call k (t,u)).completedRow=true := reports.2.2.trans c
      have won := (observeWin N D ∅ call k (t,u)).mpr (Or.inr ⟨verified,Or.inr done⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,won⟩)))
  have t₁ := (card_le_card all).trans (card_union_le _ _)
  have t₂ := card_union_le (W∪badR) badA
  have t₃ := card_union_le W badR
  rw [card_univ] at t₁
  change Fintype.card (GR×(GA×C))≤2*W.card
  omega

theorem trees {H GR GA C : Type*} [Fintype GR] [Fintype GA] [Fintype C]
    {d p y M V Q r Y : ℕ} [Fact p.Prime] (N : ℕ) (s : ZMod p)
    (F : FieldIncidences.Form d) (hQ : Q∈FifthIncoming.fieldPrimes M) (hr : r∈FifthIncoming.offsets M)
    (root : FieldIncidences.isRoot F p s.val) (K : Finset Point)
    (sub : K⊆FieldIncidences.candidates F (MainParentChildIncidences.carrier y M V Q r) Y p s.val) :
    let D:=FifthChildRationalPopulation.rawBox p M V Q r s
    let R:=FifthIncoming.childBox p y M V Q r s
    let Z:=FieldIncidences.candidates F (MainParentChildIncidences.carrier y M V Q r) Y p s.val
    let a:=fun v : Point=>r*v.2-Q*v.1
    let b:=fun v : Point=>FieldIncidences.norm F v/p
    ∀(rat : H→(v : Point)→GR→TreeResult (a v)) (rec : H→(v : Point)→GR→GA→TreeResult (b v))
      (children : H→Point→GR→GA→C→Bool),
    let rational:=fun k v g=>(rat k v g).report y
    let algebraic:=fun k v g j=>(rec k v g j).report Y
    let call:=MainRoutedGate.rankCall D N y Y a b rational
      (fun k v g (u : GA×C)=>algebraic k v g u.1) (fun k v g (u : GA×C)=>children k v g u.1 u.2)
    (∀k v,v∈K → 16*(incompleteTrees N y (rat k v)).card≤Fintype.card GR) →
    (∀k v g,v∈K → globalFactor N (rational k v g)=none → accepts y (a v) (rational k v g).factors →
      16*(incompleteTrees N Y (rec k v g)).card≤Fintype.card GA) →
    (∀k v g j,v∈K → accepts Y (b v) (algebraic k v g j).factors →
      16*((univ : Finset C).filter (fun z=>children k v g j z=false)).card≤Fintype.card C) →
    RankWins D R Z K (observe N D ∅ call) := by
  intro D R Z a b rat rec children rational algebraic _call ratBudget algBudget childBudget
  refine completeRanks D R Z K N y Y a b rational algebraic children childBudget ?_
  refine MainInternalNumerical.trees N s F hQ hr root K sub rat
    (fun k v g (u : GA×C)=>rec k v g u.1) (fun k v g (u : GA×C)=>children k v g u.1 u.2) ratBudget ?_
  intro k v g hv no paid
  rw [paddedIncomplete,Fintype.card_prod,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (algBudget k v g hv no paid)

end MainInternalCompletedGates
#print axioms MainInternalCompletedGates.trees
