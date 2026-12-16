module

public import BitYPublicData
public import BitYSetupSample
public import BitYSparseMountSolve

@[expose] public section

/-! The mixed-family, pivot and archive relations expected by the
tree compiler. Only the fields actually read by the emitter are
metered in Slot. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYPublic (RPair RRecords RRows RWord)
open BitYProbeCount (RProposal)
open BitYFamily (slot)
open NativeObservedArchive (PivotRows)
open NativeInitializedField (Proposal)
open BitYSetup.Field.Guard (read)
open MainInternalChildLoop (Outcome)

abbrev RPivots (k : ℕ) : Rel (PivotRows k) := RL (RP RPair (RP (RF k) RWord))

abbrev RProbe {N n : ℕ} (P : Proposal N n) : Rel (SignedCertificates.Probe P.f) := fun a =>
  more (RN a.p) (more (Erased _ a.prime) (more (RZ a.p a.r) (more (Erased _ a.root) (fun _=>True))))

abbrev RFamily (N k : ℕ) : Rel (Family N k) := fun F =>
  more (Arrow (RO (RF k)) (fun _=>RN) F.level)
    (more (Arrow (RO (RF k)) (fun j=>RProposal N (F.level j)) F.proposal)
    (more (Arrow (RO (RF k)) (fun _=>RI) F.bad)
    (more (Arrow (RO (RF k)) (fun _=>RN) F.probeCount)
    (more (Arrow (RO (RF k)) (fun j=>Arrow (RF (F.probeCount j)) (fun _=>RProbe (F.proposal j))) F.probes)
      (fun _=>True)))))

abbrev ROutcome (N : ℕ) {α : Type} (R : Rel α) : Rel (Outcome N α) :=
  Outcome.rec (motive:=fun _ => T → Prop) (more (variantTag 0) (fun _ => True))
    (fun x => more (variantTag 1) (more (R x) (fun _ => True)))
    (fun d h => more (variantTag 2) (more (RN d) (more (Erased _ h) (fun _ => True))))

abbrev RPublic (N k : ℕ) : Rel (ReachedPublicCursor.Public N k) :=
  ROutcome N (RP (RFamily N k) (RP (RPivots k) (RL (RP RN (RZ 2)))))

abbrev ArchiveRel := Arrow RN fun {N}=>Arrow RN fun {raw}=>Arrow RN fun {s}=>
  Arrow (RFamily N s) fun _=>Arrow (RRows raw) fun _=>Arrow (RPivots s) fun _=>
    Arrow RN fun _=>Arrow (RL RB) fun _=>RO (RP (RPublic N s) (RL RB))

structure Slot {N k : ℕ} (F : Family N k) (j : FieldSlot k) (f : T) (K : ℕ) where
  u : T
  g : T
  p : Fin (F.probeCount j)→T
  level : Call f.left (slot j) (num (F.level j)) K
  proposal : Call f.right.left (slot j) u K
  correct : RProposal N (F.level j) (F.proposal j) u
  bad : Call f.right.right.left (slot j) (integer (F.bad j)) K
  count : Call f.right.right.right.left (slot j) (num (F.probeCount j)) K
  probes : Call f.right.right.right.right.left (slot j) g K
  query : ∀ i,Call g (num i.val) (p i) K
  spec : ∀ i,RProbe (F.proposal j) (F.probes j i) (p i)
  request : ∀ i,Call u.right.right.left (num i.val) (integer ((F.proposal j).base i)) K
  Q : (F.proposal j).Q.size ≤ K
  r : (F.proposal j).r.size ≤ K
  len : (F.proposal j).tape.length ≤ K
  base : ∀ i, ((F.proposal j).base i).natAbs.size ≤ K
  tape : ∀ i, (read (F.proposal j).tape i).natAbs.size ≤ K

def Ready {N k : ℕ} (F : Family N k) (f : T) (K : ℕ) := ∀ j, Nonempty (Slot F j f K)

structure Request where
  N : ℕ
  k : ℕ
  F : Family N k
  j : FieldSlot k
  rs : Records
  priv : Bool
  f : T
  x : T
  rep : RRecords rs x
  K : ℕ
  info : Slot F j f K
  B : ℕ
  room : (BitFlagScan.row F j rs).bits ≤ B

def Request.width (r : Request) := r.K+r.B
def args (f j x b : T) := T.pair f (.pair j (.pair x b))
def Request.input (r : Request) := args r.f (slot r.j) r.x (.bit r.priv)


end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.Ready
