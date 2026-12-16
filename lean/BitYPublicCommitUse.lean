module

public import BitYPublicCommitMap

@[expose] public section

/-! The reached candidate keeps the exact candidate multiplier, both
on an incomplete child read and on a completed one. -/
noncomputable section
namespace BitYPublic.Commit
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (RReport)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open FifthPrintedGateWiring (Report)
open FifthRecursiveSourceExecution (sourceCommit)
open BitYSetup.Field (OutcomeR)
set_option maxRecDepth 34000
set_option maxHeartbeats 4800000
variable {a b c d e f g x y z t u ρ η : T} {i j k n : ℕ}
open BitAuxiliaryPaidDrive (Pay billedCandidate)
open Transaction (Bound)
open BitYSparse (AuxFits auxBits)
open BitAuxiliaryNumberSchedule (mount Frame)
open Mounted (Context Child Present)
open BitYBackend (Rate Cost)
open Floor.Rank (encode)
open Filter

def allowance (k N L : ℕ) := L+budget k N+1200

theorem allowance_rate {X : ℕ → Type} {L : Cost X} (k : ℕ) (h : Rate 0 L) :
    Rate 0 (fun N x => allowance k N (L N x)) :=
  (h.add (budget_rate k X)).add (.c 1200)

theorem supported (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ C : Context, C.N=N → C.S=mount k C.N →
      C.Q ∈ FifthIncoming.fieldPrimes C.S.height → C.r ∈ FifthIncoming.offsets C.S.height →
      AuxFits C.S C.Q C.r (auxBits k C.N) (C.S.first::C.S.tail) := by
  filter_upwards [BitYSparse.mount_fits late,eventually_gt_atTop 0] with N fits pos
  intro C eq same q r
  rw [same,eq,BitAuxiliaryNumberSchedule.mount_value pos] at q r
  rw [same,eq]
  exact fits _ _ q r

variable {C : Context} {R : Frame} {child : Child C.N} {p b L H : ℕ}
  {v : ℕ×ℕ} {r s : Report} {bits : List Bool}

theorem use (same : C.S=mount k C.N)
    (fits : AuxFits C.S C.Q C.r (auxBits k C.N) (C.S.first::C.S.tail))
    (present : Present C R child) (hr : RReport r x) (hs : RReport s y)
    (make : Call f y g i)
    (run : let work := BitAuxiliaryPaidReport.descend C.S.base (C.N.size+1) C.bad child v s
           Call g (.bits bits) (.pair (num (work bits).1) z) j ∧
           RRead (OutcomeR C.N (RL RWord)) (work bits).2 z)
    (le : i+j ≤ L+(C.N.size+1)*H) (ρ : T) :
    let e := push .nil onNone
      (Arguments.put [num C.fee,num C.N,num p,num R.child,num b,encode v,x,y,f] finishCode ρ)
    let work := BitAuxiliaryPaidReport.descend C.S.base (C.N.size+1) C.bad child v s
    let out := BitAuxiliaryPaidDrive.map work (result p v r s) bits
    Bound accept e bits out (allowance k C.N L+billedCandidate out.2*((C.N.size+1)*H)) := by
  intro e work out
  have one : billedCandidate out.2 = 1 := by
    unfold out BitAuxiliaryPaidDrive.map
    dsimp only
    cases (work bits).2 with
    | none => rfl
    | some a => cases a; rfl
  rw [one,one_mul]
  exact (candidate same fits present (saved C.fee C.N p R.child b v x y f ρ)
    hr hs make run).mono (by unfold allowance; omega)

end BitYPublic.Commit
#print axioms BitYPublic.Commit.use
