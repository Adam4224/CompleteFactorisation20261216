module

public import LateInternalExecutedAlgebraic
public import LateInternalRecursiveMachine

@[expose] public section

/-! Astra 6.2. Both reported trees in the native main recursion come
from the executed sixteenth-miss gates on the actual late schedule. -/
noncomputable section
namespace LateInternalExecutedRecognition

open Filter Finset Real FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open FifthIncomingPublic
open MainParentChildIncidences (tapeForm)
open MainExecutedGateJoin (RatCoins Algebraic attach)
open FifthPrintedGateWiring (incompleteTrees)
open MainInternalRecursiveExecution (Recognizers)
open NativeLateMainSchedule (levelBits stepDrop width)
open LateInternalGeometry
open LateInternalRanked (domain)
open LateInternalRecursiveMachine (GateBounds)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Classical Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def alg (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) :
    Algebraic N n Q r F Unit (LateInternalExecutedAlgebraic.Coins k N) where
  recognize e p _ v _ := LateInternalExecutedAlgebraic.report k N (cut k N e)
    (decide (MainInternalRationalOddsScale.high N e)) (FieldIncidences.norm F v/p)
  enter := fun _ _ s _ _ _=>s
  resume := fun _ _ s _ _ _=>s

abbrev internal (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) :=
  attach (alg k N n Q r F)

theorem gates {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀{n : ℕ},n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),
      LateInternalNormArguments.Supported k N xs →
      GateBounds (k:=k) (internal k N n Q r (tapeForm Q r (base.form Q r) xs)) := by
  filter_upwards [LateInternalExecutedAlgebraic.gate late rh lpp cp elliptic,
    MainExecutedRationalGate.cutoffTop.eventually (MainExecutedRationalGate.allReports rh (publishedFibres lpp)),
    LateInternalDepths.all late,LateInternalProfile.actual late,LateInternalGeometry.reserveReady late,
    LateInternalNormArguments.internal late,eventually_gt_atTop (0:ℕ)] with N algPay ratPay depths geom ready bounds np
  intro n dn b base Q hQ r hr xs supplied
  let F := tapeForm Q r (base.form Q r) xs
  have rM : r≤M N := by have h:=(mem_Ioc.mp hr).2; omega
  have mn := MainExecutedRationalGate.heightLe np
  have cube : N*N≤N^3 := by
    rw [pow_succ,pow_two]
    exact Nat.le_mul_of_pos_right _ np
  constructor
  · intro j key e _ _ _state v inside sm
    have fit : width k N e≤M N := ((geom e (depths j)).2.2.2.2.2.2.2).trans (by omega)
    have vM := (MainPrintedNormArguments.rawPoint key.2 fit inside).2
    have up := Nat.mul_le_mul (rM.trans mn) (vM.trans mn)
    exact ratPay N _ np (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm))
      ((Nat.sub_le _ _).trans (up.trans cube))
  · intro j key e _ _ _state v _ inside sm good _ _
    have fit := depths j
    have below := stepDrop late ready.1 fit.1 ready.2.1
    have height : FieldIncidences.norm F v/key.1.val≤N^3 :=
      bounds dn base Q hQ r hr xs supplied e fit key.1.val key.2 v inside
    exact algPay (cut k N e) (decide (MainInternalRationalOddsScale.high N e))
      (FieldIncidences.norm F v/key.1.val) below.1 (below.2.1.trans fit.2)
      (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) height
      (fun q qp qb qd _=>good q qp qb qd)

end LateInternalExecutedRecognition
set_option linter.hashCommand false in
#print axioms LateInternalExecutedRecognition.gates
