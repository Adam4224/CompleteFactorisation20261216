module

public import BitPrivatePaidScreen
public import BitYPublicData

@[expose] public section

/-! Freeze the private source's genus trial at the actual implementation
and expose the representation needed by the surrounding screen. -/
namespace BitYSource
open BitXCode BitYCost
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open PrivateWordProduct (Records)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def single (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N Q r : ℕ) (top : Fin 5 → BitPrivateTopInput.Params)
    (sched : BitPrivateRecursiveInput.Schedule)
    {n : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (p : ℕ) :
    Input (Outcome N Word) :=
  BitPrivateSinglePrime.single rh grh BitCantorBudgetedTrial.execute N Q r top sched f xs bad p

def source {N : ℕ} (_pos : 0<N) := @BitPrivateSlotInput.sourceInput N

def mount {k N n m : ℕ} [NeZero N] (D : Data k N n m) (table : FieldSlot N.size → ProbeNumbers)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) : Counts → ℕ → Input (SlotReply N Records) :=
  let cols := BitPrivateInitializedSlot.columns k N n m table
  let caps := BitPrivateInitializedSlot.caps k N cols
  let Q := D.z.val.1.1
  let r := D.z.val.1.2
  let f := FifthSourcePairCase.fixed n Q r (D.main.base.c Q r) (D.main.base.e Q r)
  let xs := D.z.val.2
  let bad := (table none).bad
  let descend := single rh grh N Q r (BitPrivateNumberSchedule.top k N)
    (BitPrivateNumberSchedule.schedule k N) f xs bad
  BitPrivateSlotInput.slotInput pos caps (BitPrivatePaidScreen.gate rh grh k N)
    (source pos Q r descend)

theorem same : @mount = @BitPrivatePaidScreen.mount := rfl

def raised (c : T) (rows : ℕ) :=
  T.pair c.left (.pair c.right.left (.pair (num (rows+1)) .nil))

def Reply (c : T) (rows : ℕ) (z : T) : Prop :=
  z = .nil ∨
  (∃ t : List Bool, z = .pair (.pair (.pair (.tag 0) (.pair c .nil)) (.bits t)) .nil) ∨
  (∃ (r : T) (t : List Bool), z = .pair (.pair
    (.pair (.tag 1) (.pair (raised c rows) (.pair r .nil))) (.bits t)) .nil) ∨
  (∃ (f : T) (t : List Bool), z = .pair (.pair (.pair (.tag 2) (.pair f .nil)) (.bits t)) .nil)

def Source (N : ℕ) (g : T) (K : ℕ) : Prop :=
  ∀ {a : ℕ} (st : State a), launchable N st → 0<a → a≤N → a.Coprime N →
    ∀ fs, RL BitYPublic.RPair st.factors fs → ∀ (c : T) (rows : ℕ), c.right.right.left=num rows →
    ∀ bits : List Bool, ∃ v y i j l m u z,
      Call g (num a) v i ∧ Call v fs y j ∧ Call y c u l ∧ Call u (.bits bits) z m ∧
      i+j+l+m ≤ K+15*rows.size+150 ∧ Reply c rows z

end BitYSource
#print axioms BitYSource.same
