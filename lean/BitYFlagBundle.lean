module

public import BitYFlagResident
public import BitYFlagProposal
public import BitYFlagAccess

@[expose] public section

/-! Four small slot projections and the retained probe closure assemble
the five family fields. The probe vector need not be copied. -/
namespace BitYFlag
open BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open BitYSetup (RSeed)
open BitYProbeCount (RProposal RNumbers FinCalls)
open BitYFamily (I Q slot Lookups)
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open NativeLateMainJointLaw (Tape)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open BitPublicResidentField (family)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000
noncomputable section

open BitYSparseCode (push idx)
open BitYBaseCalls (Coefficients)
open BitYProbeCount (evaluation_unique)
open LateOpenedFieldColumns (ofDraw)
open FifthIncoming (fieldPrimes offsets)
variable {N n k m H C K : ℕ} {d x y t b u : T}

open BitYProbeCount (access)
variable [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}

open BitPublicResidentField (assemble)

def levelBody : T := .branch .arg (.fst (.fst .outer)) (.snd (.fst .outer))
def metaCall : T := .app (.snd (.snd (.snd .outer))) .arg
def badBody : T := .fst metaCall
def countBody : T := .fst (.snd (.snd (.snd (.snd metaCall))))

noncomputable def bundle (n m : ℕ) (d u b : T) :=
  let v := capture n m d u b
  T.pair (.pair levelBody v) (.pair (.pair proposalBody v) (.pair (.pair badBody v)
    (.pair (.pair countBody v) (.pair u .nil))))

omit [NeZero N] in
theorem level_call (n m : ℕ) (d u b : T) (j : FieldSlot N.size) :
    Call (.pair levelBody (capture n m d u b)) (BitYFamily.slot j)
      (num (levels n m j)) 8 := by
  apply Call.body
  cases j with
  | none => exact Within.no Within.arg Within.outer.left.left
  | some i => exact Within.yes Within.arg Within.outer.left.right

omit [NeZero N] in
theorem is_slot (j : FieldSlot N.size) (z : T) (h : I N.size j z) : z=BitYFamily.slot j := by
  cases j with
  | none => exact h
  | some i => obtain ⟨_,rfl,rfl⟩ := h; rfl

omit [NeZero N] in
theorem number_call (n m : ℕ) (d u : T) (j : FieldSlot N.size)
    {num : ProbeNumbers} {z : T}
    (call : Call b (BitYFamily.slot j) z C) (r : RNumbers num z) :
    Call (.pair badBody (capture n m d u b)) (BitYFamily.slot j)
      (integer num.bad) (C+15) ∧
    Call (.pair countBody (capture n m d u b)) (BitYFamily.slot j)
      (BitXCode.num num.count) (C+15) := by
  have h (p : T) : Within metaCall (push (BitYFamily.slot j) p (capture n m d u b)) z
      (6+2+C+1) := call.run Within.outer.right.right.right Within.arg
  constructor
  · rw [←show z.left=integer num.bad from r.1]
    exact Call.body ((h badBody).fst.mono (by omega))
  · rw [←show z.right.right.right.right.left=BitXCode.num num.count from r.2.2.2.2.1]
    exact Call.body ((h countBody).snd.snd.snd.snd.fst.mono (by omega))

theorem bundle_exact (known : ∀ i,a i=numbers (D.P i) (width N))
    (hd : RData k N n m D d) (hu : Arrow (I N.size) (Q D.P) out u)
    (hb : Arrow (I N.size) (fun _=>RNumbers) a b) :
    RFamily N N.size (family D out a known) (bundle n m d u b) := by
  rw [actual]
  refine ⟨?_,proposal_exact hd u b,?_,?_,probe_read known hu,trivial⟩
  · intro j x hx
    rw [is_slot j x hx]
    exact ⟨_,(level_call n m d u b j).value,rfl⟩
  · intro j x hx
    rw [is_slot j x hx]
    obtain ⟨z,ev,h⟩ := hb j _ (slot_ok j)
    obtain ⟨_,c⟩ := BitYBird.call_exists ev
    exact ⟨_,(number_call n m d u j c h).1.value,rfl⟩
  · intro j x hx
    rw [is_slot j x hx]
    obtain ⟨z,ev,h⟩ := hb j _ (slot_ok j)
    obtain ⟨_,c⟩ := BitYBird.call_exists ev
    exact ⟨_,(number_call n m d u j c h).2.value,rfl⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.bundle_exact
