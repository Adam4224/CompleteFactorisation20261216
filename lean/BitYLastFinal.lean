module

public import BitYLastTicket
public import BitYLastDense
public import BitYLastFactor
public import BitYBackendFinish

@[expose] public section

/-! A real row reply induces the precise input to the reconstruction
bound, including the starting scalar, chronological keys, and the
length invariant for the sparse payload. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYFlagPublic (Visit)
open BitYBackend (Final)
open PrivateChronological (Row)
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
open BitPublicFinalCursor (readSlotsWith)
open BitPublicPaidTerminal (numericalRows)
variable {k N : ℕ} (v : Visit k N)

def Prior (s : ℕ) (xs : List (ℕ×Row N)) :=
  letI := v.nz
  ∃ pos input obs kept,
    BitPrivatePaidPublic.capture v.D v.a v.rh v.grh pos input =
      (some (s,.returned obs kept .rows xs),v.bits) ∧
    readSlotsWith k N kept=some v.log

theorem prior_bounds {s : ℕ} {xs : List (ℕ×Row N)} (h : Prior v s xs) :
    xs.length ≤ BitPrivateInitializedSlot.raw k N ∧
    ∀ x∈xs,x.1<BitPrivateInitializedSlot.raw k N := by
  let _ := v.nz
  obtain ⟨pos,input,obs,kept,c,_⟩ := h
  have t := bounded (N:=N)
    (KalaiBinaryClassCursor.accepted v.rh v.grh N
      (BitPrivateCachedOutput.drawLimits N (BitPrivateInitializedSlot.raw k N)))
    (fun _ => BitPrivatePaidScreen.mount v.D v.a v.rh v.grh pos)
    (BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N v.n v.m v.a))
    (BitPrivateInitializedSlot.raw k N) input
    (s,.returned obs kept .rows xs) (congrArg Prod.fst c)
  simpa only [Bounded,zero_add] using t

theorem equation :
    let _ := v.nz
    source v = v.outcome.bind fun q =>
      BitYFlagSolve.«continue» v.D v.out v.a v.known v.log q.1 q.2 := by
  intro inst
  unfold source
  rw [BitYFlagPublic.read_eq]
  unfold BitYPublic.Go.read SmallFactorStreamedTrials.thenRead
  rw [show BitAuxiliaryPaidDrive.cursor
      (BitYPublic.Go.paid k N v.m v.rh v.grh (BitPublicPivotCursor.draws v.D) v.forms
        (fun i => (v.a (BitPublicPivotCursor.auxSlot v.D i)).bad) v.log)
      v.bits = v.outcome from rfl]
  cases v.outcome with
  | none => rfl
  | some q => cases q; rfl

theorem final_input {s : ℕ} {xs : List (ℕ×Row N)}
    (h : Prior v s xs) {f : Family N N.size} {qs : PivotRows N.size}
    {p : List (ℕ×ZMod 2)} {tail : List Bool}
    (out : source v=some (.row (f,qs,p),tail)) :
    let _ := v.nz
    ∃ z : Final k N, z.start=s ∧ z.scalars=xs ∧ z.call.payload=p ∧
      z.call.archive=⟨numericalRows k N v.log,qs⟩ ∧ z.call.F=f := by
  intro inst
  obtain ⟨count,indices⟩ := prior_bounds v h
  rw [equation] at out
  cases e : v.outcome with
  | none => rw [e] at out; contradiction
  | some pair =>
    obtain ⟨reply,t⟩ := pair
    cases reply with
    | failed | factor => simp [e,BitYFlagSolve.«continue»,BitXUncut.solve] at out
    | row ws =>
      let sp : v.sparse := ⟨ws,t,e⟩
      let a := v.backend sp
      have eq : v.outcome=some (.row a.ws,a.tail) := Classical.choose_spec (Classical.choose_spec sp)
      rw [eq] at out
      change BitXUncut.archive a.F a.archive.privateRows a.archive.pivotRows a.mark a.tail =
        some (.row (f,qs,p),tail) at out
      obtain ⟨rfl,rfl,len⟩ := dense out
      exact ⟨⟨{a with payload:=p},s,xs,count,indices,len⟩,rfl,rfl,rfl,rfl,rfl⟩

end
end BitYLast
#print axioms BitYLast.final_input
