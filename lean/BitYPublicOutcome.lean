module

public import BitYPublicData
public import BitYSetupFieldAdapter
public import BitYPrePrimitives

@[expose] public section

/-! The paid queue and field scan branch only on the presence and
outcome tags. Tail words are always passed by their existing pointer. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)


abbrev Bill (α : Type) := ℕ × Option (α × List Bool)
abbrev OutcomeBill (N : ℕ) (α : Type) := Bill (Outcome N α)
abbrev ROutcome {α : Type} (N : ℕ) (R : Rel α) := RBill (OutcomeR N R)
abbrev RReply {α : Type} (N : ℕ) (R : Rel α) := RRead (OutcomeR N R)

def row (v : T) := T.pair (.tag 1) (.pair v .nil)
def failed := T.pair (.tag 0) .nil
def yes (v t : T) := T.pair (.pair v t) .nil
def accept (v t : T) := T.mk (.mk v t) (.literal .nil)
def send (v : T) := T.mk (.literal (.tag 1)) (.mk v (.literal .nil))
def tag (x : T) : T := .fst (.fst (.fst x))
def value (x : T) : T := .fst (.snd (.fst (.fst x)))
def tail (x : T) : T := .snd (.fst x)
def isRow (x off on : T) : T := .branch x off
  (.branch (tag x) off (.branch (.snd (tag x)) on off))
def isFailed (x off on : T) : T := .branch x off (.branch (tag x) on off)

variable {α β : Type} {R : Rel α} {S : Rel β} {N : ℕ} {c ρ v x y t p a b : T} {i j : ℕ}

theorem accept_run (u : Within a ρ x i) (h : Within b ρ y j) :
    Within (accept a b) ρ (yes x y) (i+j+3) :=
  (u.mk h).mk Within.literal

theorem send_run (u : Within a ρ x i) : Within (send a) ρ (row x) (i+4) :=
  (Within.literal.mk (u.mk Within.literal)).mono (by omega)

theorem val_run {w : T} (h : Within p ρ (yes v t) i) (eq : v.right.left=w) :
    Within (value p) ρ w (i+4) := eq ▸ h.left.left.snd.fst

theorem tail_run (h : Within p ρ (yes v t) i) : Within (tail p) ρ t (i+2) := h.left.right

theorem isRow_none (h : Within p ρ .nil i) (f : Within a ρ y j) :
    Within (isRow p a b) ρ y (i+j+1) := h.no f

theorem isRow_failed (h : Within p ρ (yes v t) i) (eq : v.left=.nil)
    (f : Within a ρ y j) : Within (isRow p a b) ρ y (2*i+j+5) := by
  have s : Within (tag p) ρ .nil (i+3) := by
    have u := h.left.left.fst
    rw [eq] at u
    exact u
  exact (h.yes (s.no f)).mono (by omega)

theorem isRow_factor (h : Within p ρ (yes v t) i) (eq : v.left=.tag 2)
    (f : Within a ρ y j) : Within (isRow p a b) ρ y (3*i+j+10) := by
  have s : Within (tag p) ρ (.pair .nil (.pair .nil .nil)) (i+3) := by
    have u := h.left.left.fst
    rw [eq] at u
    exact u
  exact (h.yes (s.yes (s.right.yes f))).mono (by omega)

theorem isRow_yes (h : Within p ρ (yes v t) i) (eq : v.left=.tag 1)
    (f : Within b ρ y j) : Within (isRow p a b) ρ y (3*i+j+10) := by
  have s : Within (tag p) ρ (.pair .nil .nil) (i+3) := by
    have u := h.left.left.fst
    rw [eq] at u
    exact u
  exact (h.yes (s.yes (s.right.no f))).mono (by omega)

theorem isFailed_yes (h : Within p ρ (yes v t) i) (eq : v.left=.nil)
    (f : Within b ρ y j) : Within (isFailed p a b) ρ y (2*i+j+5) := by
  have s : Within (tag p) ρ .nil (i+3) := by
    have u := h.left.left.fst
    rw [eq] at u
    exact u
  exact (h.yes (s.no f)).mono (by omega)

theorem isFailed_no {k : ℕ} (h : Within p ρ (yes v t) i) (eq : v.left=.tag (k+1))
    (f : Within a ρ y j) : Within (isFailed p a b) ρ y (2*i+j+5) := by
  have s : Within (tag p) ρ (.pair .nil (.tag k)) (i+3) := by
    have u := h.left.left.fst
    rw [eq] at u
    exact u
  exact (h.yes (s.yes f)).mono (by omega)

theorem app_call {f u z : T} (h : Apply f u z) : ∃ k, Call f u z k :=
  BitYBird.call_exists h

theorem unique_list {xs : List ℕ} {v : T} (h : RL RN xs v) :
    v = xs.foldr (fun x t => .pair (num x) t) T.nil := by
  induction xs generalizing v with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨_,z,rfl,rfl,hz⟩ := h
    rw [List.foldr_cons,ih hz]

end BitYPublic
#print axioms BitYPublic.isRow_yes
