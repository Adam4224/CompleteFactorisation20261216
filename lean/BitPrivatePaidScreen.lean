module

public import BitCantorPaidTreeBound
public import BitPrivateInitializedSlot

@[expose] public section

/-! The reached five-screen cursor uses the paid cofactor walk at its
genus paidWalk. It feeds the returned tree and suffix to the existing fast
cursor, then returns the actual stamped result to the slot. -/
namespace BitPrivatePaidScreen

open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open PrivateWordProduct (Records)
open SmallFactorStreamedTrials (Input)
open BitCantorPaidTree (Receipt)
open BitCantorPaidTreeBound (allowance guarded)

set_option maxHeartbeats 2100000

def paidWalk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) (i : Fin 5) (a : ℕ)
    (pos : 0<a) (tape : List Bool) : Receipt (SmallPart.Tree a) :=
  let base := BitScreenArithmeticCutoffs.baseCutoff k N i
  guarded rh grh base N.size N a N pos (allowance N base N.size a) tape

theorem prefix_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) (i : Fin 5) (a : ℕ)
    (pos : 0<a) (within : a≤N) (tape : List Bool) : (paidWalk rh grh k N i a pos tape).paid ≤
      allowance N (BitScreenArithmeticCutoffs.baseCutoff k N i) N.size a :=
  BitCantorPaidTreeBound.guarded_bound rh grh _ _ _ _ _ pos within _ tape

def gate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) (i : Fin 5) (a : ℕ)
    (pos : 0<a) : Input (Report N i a) :=
  BitScreenArithmeticNativeGate.run rh grh k N i a pos
    (fun tape => (paidWalk rh grh k N i a pos tape).out)

theorem gate_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) (pn : 0<N)
    (i : Fin 5) (a : ℕ) (pos : 0<a) : gate rh grh k N i a pos = (ReachedNativeFiveScreens.gate rh grh k N i a pos).read := by
  apply BitScreenArithmeticNativeGate.run_agrees rh grh k N pn i a pos
  funext tape
  rw [paidWalk,BitCantorPaidTreeBound.guarded_eq rh grh _ _ _ _ _ pos _ tape (Nat.le_refl _),
    BitScreenArithmeticCutoffs.base_cutoff_eq k pn i]

def mount {k N n m : ℕ} [NeZero N] (D : Data k N n m) (table : FieldSlot N.size → ProbeNumbers)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) : Counts → ℕ → Input (SlotReply N Records) :=
  let cols := BitPrivateInitializedSlot.columns k N n m table
  let caps := BitPrivateInitializedSlot.caps k N cols
  let Q := D.z.val.1.1
  let r := D.z.val.1.2
  let f := FifthSourcePairCase.fixed n Q r (D.main.base.c Q r) (D.main.base.e Q r)
  let xs := D.z.val.2
  let bad := (table none).bad
  let single := BitPrivateSinglePrime.single rh grh BitCantorBudgetedTrial.execute N Q r (BitPrivateNumberSchedule.top k N)
    (BitPrivateNumberSchedule.schedule k N) f xs bad
  BitPrivateSlotInput.slotInput pos caps (gate rh grh k N) (BitPrivateSlotInput.sourceInput Q r single)

theorem mount_eq {k N n m : ℕ} [NeZero N] (D : Data k N n m) (table : FieldSlot N.size → ProbeNumbers)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) :
    mount D table rh grh pos = BitPrivateInitializedSlot.mount D table rh grh pos BitCantorBudgetedTrial.execute := by
  have eq : gate rh grh k N = fun i a pa => BitScreenArithmeticNativeGate.runWithTrial rh grh k N i a pa
      BitCantorBudgetedTrial.execute := by
    funext i a pa
    exact (gate_eq rh grh k N pos i a pa).trans
      (BitScreenArithmeticNativeGate.run_with_trial_agrees rh grh k N pos i a pa BitCantorBudgetedTrial.execute
        (BitCantorBudgetedTrial.exact_trial rh grh)).symm
  rw [mount,eq,BitPrivateInitializedSlot.mount]
  rfl

end BitPrivatePaidScreen

set_option linter.hashCommand false in
#print axioms BitPrivatePaidScreen.mount_eq
