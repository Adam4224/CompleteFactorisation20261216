module

public import BitTapeAgainCorrect
public import BitTapeDFSReverse
public import BitTapeDFSLoop
public import BitTapeStatusProgram

@[expose] public section

/-! Retry a returning block which restores the input on a miss. The
cutoff n is a proof bound, never an input to the machine. A successful
return empties the loop guard. -/
noncomputable section
namespace BitTape.Restart
open BitZFair (law)
open MeasureTheory
open Watch (ticks)
open Status.Program (source target body Board Core)
open scoped ENNReal
variable {I : Type} (B : Draw.Block I) (i : I) (m : Store I Cell)

def trial := Status.tag (body B) (.inl i)
def initial := Status.enterTag (source B m)
def repeated := Again.machine (trial B i) Status.accept (initial B m).control

variable {B i m}

structure Bound (B : Draw.Block I) (i j : I) (m : Store I Cell) (n : ℕ)
    (ok : Store I Cell → Prop) : Prop where
  guard : m j≠[]
  run : ∀ w : Stream, ∃ s xs a, B.Exec m s xs a ∧ Draw.Covers w 0 xs ∧ 2*a≤n ∧
    (if (s i).head?=some (.bit true) then s j=[] ∧ ok s else s=m)

theorem inner {w : Stream} {s : Store I Cell} {xs : List Bool} {a n : ℕ}
    (h : B.Exec m s xs a) (e : Draw.Covers w 0 xs) (le : 2*a≤n) (i : I) :
    (trial B i).after (initial B m) (n+1) w=Status.close (target B s xs) (.inl i) := by
  obtain ⟨stop,t,lt,eq,_⟩ := Status.halts_tag (body B) (.inl i) (Status.Program.paid B h e)
  change (trial B i).after (initial B m) t w=_ at eq
  exact ((trial B i).absorb (initial B m) w (lt.trans (Nat.succ_le_succ le))
    (by rw [eq];exact stop)).trans eq

theorem flag (B : Draw.Block I) (s : Store I Cell) (xs : List Bool) (i : I) :
    Status.flagged (target B s xs) (.inl i)=true ↔ (s i).head?=some (.bit true) := by
  rw [Status.flagged,decide_eq_true_eq]
  change (BitTape.load (s i)).head=some (.bit true) ↔ _
  rw [load_head]

theorem attempt {w : Stream} {s : Store I Cell} {xs : List Bool} {a n : ℕ}
    (h : B.Exec m s xs a) (e : Draw.Covers w 0 xs) (le : 2*a≤n) (i : I) :
    Retry.good (trial B i) Status.accept (initial B m) (n+1) w ↔
      (s i).head?=some (.bit true) := by
  rw [Retry.good,inner h e le i]
  exact flag B s xs i

theorem early {w : Stream} {s : Store I Cell} {xs : List Bool} {a n : ℕ}
    (h : B.Exec m s xs a) (e : Draw.Covers w 0 xs) (le : 2*a≤n) (i : I) :
    B.Exec m s xs ((ticks (trial B i) w (initial B m) (n+1))/2) := by
  let M := body B
  let x := source B m
  let t := ticks (trial B i) w (initial B m) (n+1)
  have d : (trial B i).after (initial B m) t w=Status.close (target B s xs) (.inl i) :=
    (Watch.ticks_eq _ _ _ _).trans (inner h e le i)
  apply Draw.Block.tighten h e
  rw [Nat.zero_add]
  change M.Halts w x (target B s xs) t
  have paid := Status.Program.paid B h e
  apply Machine.AtMost.halts _ paid.1
  generalize t = u at d ⊢
  cases u with
  | zero => have h' := congrArg State.control d; cases h'
  | succ t =>
    change (Status.tag M (.inl i)).after (Status.enterTag x) (t+1) w=_ at d
    rw [Status.after] at d
    split at d
    next stop => exact ⟨t,by omega,paid.final stop⟩
    next => have h' := congrArg State.control d; cases h'

variable {j : I} {n : ℕ} {ok : Store I Cell → Prop}
theorem Bound.ready (h : Bound B i j m n ok) :
    Again.Ready (trial B i) Status.accept (initial B m) (n+1) := by
  constructor
  · rfl
  · intro w
    obtain ⟨s,xs,a,g,e,le,_⟩ := h.run w
    rw [inner g e le i]; rfl
  · intro w miss
    obtain ⟨s,xs,a,g,e,le,out⟩ := h.run w
    rw [attempt g e le i] at miss
    rw [ite_eq_right miss] at out
    rw [inner g e le i,out]; rfl

end BitTape.Restart
#print axioms BitTape.Restart.Bound.ready
