module

public import BitYSourceChildStep
public import BitYPublicChildSlope
public import BitYFlagGateSlope

@[expose] public section

/-! Child semantics and the exact affine coefficient of the recursive
fee. The descent depth is not used as a unary time budget. -/
namespace BitYSource.Kids
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame input_eq)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateChildrenInput (children childList descend)
open FifthSourceIncidence (pointSlope)
open BitYPre (indexed)
open BitYSource.Frame (ResultBound pred_run)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {N m q i j k W M K L : ℕ} {qs : List ℕ}
  {p ρ b c x y g t : T} {on : Prop} {bits : List Bool} {v : ℕ×ℕ}

variable {f : Branch N}

open BitYPublic.Children (slopeCode slopeFee)
open Floor.Rank (encode)
open BitYFlagGates (slopeCost slope_bound)

def arg (q : ℕ) (s : ZMod q) (t : List Bool) := T.pair (num q) (.pair (residue q s) (.bits t))

def Ready (on : Prop) (f : Branch N) (g : T) (W K : ℕ) :=
  ∀ q : ℕ, q.Prime → q.size≤3*N.size+1 → ∀ s bits, ∃ z i,
    Call g (arg q s bits) z i ∧ RReply N RWord (f q s bits) z ∧
      (on → i≤K ∧ ∀ w t,f q s bits=some (.row w,t) → w.length≤W)

def loop :=
  let q := T.fst (.fst .arg)
  let h := T.app (.app slopeCode q) (.snd .outer)
  let move := T.app (.fst .outer) (.mk q (.mk h (.snd (.snd .arg))))
  T.branch (.fst .arg) (accept (.literal (row .nil)) (.snd (.snd .arg)))
    (.branch (.fst (.snd .arg)) (accept (.literal failed) (.snd (.snd .arg)))
      (.app (.lam back) move))

def tick (N M W L : ℕ) := slopeCost N M + 30*W + 15*L + 240

def price (N M W L K m : ℕ) := m*(K+tick N M W L)+24

theorem loop_run (h : Ready on f g W K) (ok : ∀ q∈qs, q.Prime ∧ q.size≤3*N.size+1)
    (hv : on → v.1.size+v.2.size≤M) (hx : RL RN qs x) (hm : m.size≤L) (bits : List Bool) :
    ResultBound on loop (frame (group x m (.bits bits)) loop (.pair g (encode v)))
      (walk f v m qs bits) (price N M W L K m) := by
  induction qs generalizing m x bits with
  | nil =>
    change x=.nil at hx
    subst x
    have u : Within .arg (frame (group .nil m (.bits bits)) loop (.pair g (encode v)))
        (group .nil m (.bits bits)) 2 := .arg
    have nil : walk f v m [] bits=some (.row [],bits) := by cases m <;> rfl
    rw [nil]
    exact ⟨_,_,u.left.no (accept_run Within.literal u.right.right),
      ⟨_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits bits⟩,fun _=>by unfold price; omega⟩
  | cons q qs ih =>
    obtain ⟨_,x,rfl,rfl,hx⟩ := hx
    let l := T.pair (num q) x
    have u : Within .arg (frame (group l m (.bits bits)) loop (.pair g (encode v)))
        (group l m (.bits bits)) 2 := .arg
    cases m with
    | zero =>
      have z := u.right.left
      rw [num_zero] at z
      exact ⟨_,_,u.left.yes (z.no (accept_run Within.literal u.right.right)),
        ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun _=>by unfold price; omega⟩
    | succ m =>
      obtain ⟨prime,fit⟩ := ok q List.mem_cons_self
      have slope := Children.slope (v:=v) prime.pos u.left.left Within.outer.right
      obtain ⟨z,j,run,r,bd⟩ := h q prime fit (pointSlope q v) bits
      have visit := run.run Within.outer.left (u.left.left.mk (slope.mk u.right.right))
      have later := ih (fun a ha=>ok _ (List.mem_cons_of_mem _ ha)) hx
        ((Nat.size_le_size (Nat.le_succ _)).trans hm)
      obtain ⟨out,i,ev,rep,small⟩ := step_run r (on:=on) (W:=W) (fun paid=>(bd paid).2) later q bits
      rw [cons]
      refine ⟨_,_,u.left.yes (u.right.left.positive (Nat.succ_pos _)
        (Within.app .lam visit ev)),rep,fun paid=>?_⟩
      have c := slope_bound (hv paid) fit
      have b₀ := (bd paid).1
      have b₁ := small paid
      unfold price tick at b₁ ⊢
      rw [Nat.succ_mul m]
      omega

end
end BitYSource.Kids
set_option linter.hashCommand false in
#print axioms BitYSource.Kids.loop_run
