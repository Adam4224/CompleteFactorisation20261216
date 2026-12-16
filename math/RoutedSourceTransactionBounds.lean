module

public import RoutedSourceTransaction

@[expose] public section

/-! Astra 6.2. Exact failure count for the capped physical source
transaction. Unread blocks and unread child slots are independent padding. -/

noncomputable section
namespace RoutedSourceTransaction
open Finset FifthPrintedStoppedSource MainInternalChildLoop
open FifthOwnRawSearch (rankSpace)
open FifthPrintedGateWiring (Report accepts rawChecks globalFactor misses)
open scoped Classical

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

universe u

variable {N p y Y : ℕ} {D R Z K : Finset Point} {a b : Point→ℕ} {H GR GA C : Type u}
variable [Fintype GR] [Fintype GA] [Fintype C]

private theorem padMisses (N y x : ℕ) (r : GA→Report) :
    (misses N y x (fun j : GA×C=>r j.1)).card=(misses N y x r).card*Fintype.card C := by
  have eq : misses N y x (fun j : GA×C=>r j.1) =
      misses N y x r ×ˢ (univ : Finset C) := by
    ext j
    simp only [misses,mem_filter,mem_product,mem_univ,true_and,and_true]
  rw [eq,card_product,card_univ]

structure GateBounds (S : Code N p y Y D a b H GR GA C) (R Z K : Finset Point) : Prop where
  rationalPoint : ∀v∈D,rawChecks v → ∀fs,accepts y (a v) fs → v∈R
  algebraicPoint : ∀v∈R,∀fs,accepts Y (b v) fs → v∈Z
  cleanPoint : ∀v∈K,rawChecks v
  rationalBudget : ∀h v,v∈K → 16*(misses N y (a v) (S.rational h v)).card≤Fintype.card GR
  algebraicBudget : ∀h v g,v∈K → globalFactor N (S.rational h v g)=none →
    accepts y (a v) (S.rational h v g).factors →
    16*(misses N Y (b v) (S.algebraic h v g)).card≤Fintype.card GA
  childBudget : ∀h v g j,v∈K → accepts Y (b v) (S.algebraic h v g j).factors →
    16*((univ : Finset C).filter (fun cs=>(children S h v g j cs).2.failedFlag=true)).card≤Fintype.card C

theorem GateBounds.rankWins (S : Code N p y Y D a b H GR GA C) (gates : GateBounds S R Z K) :
    RankWins D R Z K (observe N D ∅ (call S)) := by
  apply MainInternalCompletedGates.completeRanks D R Z K N y Y a b S.rational S.algebraic (finish S)
  · intro h v g j hk accepted
    have eq : ((univ : Finset C).filter (fun cs=>finish S h v g j cs=false)) =
        (univ.filter (fun cs=>(children S h v g j cs).2.failedFlag=true)) := by
      ext cs
      rw [mem_filter,mem_filter]
      simp only [mem_univ,true_and,finish]
      cases (children S h v g j cs).2.failedFlag <;> decide
    rw [eq]
    exact gates.childBudget h v g j hk accepted
  · refine MainRoutedGate.rankGates D R Z K N y Y a b
      gates.rationalPoint gates.algebraicPoint gates.cleanPoint S.rational
      (fun h v g (u : GA×C)=>S.algebraic h v g u.1)
      (fun h v g (u : GA×C)=>finish S h v g u.1 u.2) gates.rationalBudget ?_
    intro h v g hv noFactor accepted
    rw [padMisses,Fintype.card_prod,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (gates.algebraicBudget h v g hv noFactor accepted)

theorem abortCardWithRanks (S : Code N p y Y D a b H GR GA C)
    (law : RankWins D R Z K (observe N D ∅ (call S)))
    (rD : R⊆D) (zR : Z⊆R) (kZ : K⊆Z)
    (invAlg invRaw : ℕ) (algPos : 0< invAlg) (rawPos : 0< invRaw)
    (algPrice : R.card≤4*invAlg*K.card) (candidatePrice : Z.card≤16*K.card)
    (rawPrice : rankSpace D.card≤256*invRaw*K.card) (initial : H) :
    MainInternalDepthFirst.budgetScale N*
        ((univ : Finset (SearchTape N D GR GA C invRaw)).filter
          (fun ts=>(run S invAlg invRaw ts initial).2.failedFlag=true)).card ≤
      Fintype.card (SearchTape N D GR GA C invRaw) := by
  let U := RankBlock D GR GA C
  let t := rawFromInverse invRaw N
  let A := algebraicCap N invAlg
  let B := candidateCap N
  let fails : List U→Bool := fun ts=>(search S ts A B initial).2.failedFlag
  change MainInternalDepthFirst.budgetScale N*
    ((univ : Finset (Tape U t)).filter (fun ts=>fails (MainInternalFreshTape.toList t ts)=true)).card≤
    Fintype.card (Tape U t)
  rw [MainInternalFreshTape.wordFailures,MainInternalFreshTape.wordCard]
  change MainInternalDepthFirst.budgetScale N*
    CommonField.mass (tapes (blocks D (GR×(GA×C))) t)
      (fun ts=>CommonField.flag (fails ts))≤(tapes (blocks D (GR×(GA×C))) t).length
  simp only [fails,searchFlag,stoppedOnTapes,tapesLength]
  exact pricedCompletedRanks law rD zR kZ (fun h u=>(trial S h u).next)
    N invAlg invRaw algPos rawPos initial algPrice candidatePrice rawPrice

theorem abortCard (S : Code N p y Y D a b H GR GA C)
    (gates : GateBounds S R Z K) (rD : R⊆D) (zR : Z⊆R) (kZ : K⊆Z)
    (invAlg invRaw : ℕ) (algPos : 0< invAlg) (rawPos : 0< invRaw)
    (algPrice : R.card≤4*invAlg*K.card) (candidatePrice : Z.card≤16*K.card)
    (rawPrice : rankSpace D.card≤256*invRaw*K.card) (initial : H) :
    MainInternalDepthFirst.budgetScale N*
        ((univ : Finset (SearchTape N D GR GA C invRaw)).filter
          (fun ts=>(run S invAlg invRaw ts initial).2.failedFlag=true)).card ≤
      Fintype.card (SearchTape N D GR GA C invRaw) :=
  abortCardWithRanks S (gates.rankWins S) rD zR kZ invAlg invRaw algPos rawPos
    algPrice candidatePrice rawPrice initial

theorem abortProbability (S : Code N p y Y D a b H GR GA C)
    [Nonempty (SearchTape N D GR GA C invRaw)]
    (gates : GateBounds S R Z K) (rD : R⊆D) (zR : Z⊆R) (kZ : K⊆Z)
    (invAlg : ℕ) (algPos : 0< invAlg) (rawPos : 0< invRaw)
    (algPrice : R.card≤4*invAlg*K.card) (candidatePrice : Z.card≤16*K.card)
    (rawPrice : rankSpace D.card≤256*invRaw*K.card) (initial : H) :
    (((univ : Finset (SearchTape N D GR GA C invRaw)).filter
          (fun ts=>(run S invAlg invRaw ts initial).2.failedFlag=true)).card:ℝ) /
      (Fintype.card (SearchTape N D GR GA C invRaw):ℝ) ≤
        1/(MainInternalDepthFirst.budgetScale N:ℝ) := by
  have count := abortCard S gates rD zR kZ invAlg invRaw algPos rawPos
    algPrice candidatePrice rawPrice initial
  have s0 : 0<(MainInternalDepthFirst.budgetScale N:ℝ) := by
    norm_cast
    unfold MainInternalDepthFirst.budgetScale
    positivity
  have c0 : 0<(Fintype.card (SearchTape N D GR GA C invRaw):ℝ) := by positivity
  apply (div_le_div_iff₀ c0 s0).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast count

#print axioms GateBounds.rankWins
#print axioms abortCard
#print axioms abortProbability

end RoutedSourceTransaction
