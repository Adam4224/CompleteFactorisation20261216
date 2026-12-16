module

public import BitYSourceGuard
public import BitYBirdTable

@[expose] public section

/-! The finite-depth call stack has a pair for the depth and level and
a pointer to the shared form and schedule. Costs are stated on reached
levels. A carry and a branching frame use the same next level. -/
namespace BitYSource.Climb
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq fstFast sndFast)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L D : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {on : Prop} {fee : ReportFee}

open BitPrivateRecursiveInput (Schedule Level legalTest)
open Rank.Region (power power_run power_bound Width)
open BitYPre (le_apply succ_apply)
open BitYArithmetic (powStepCost powCost)
open Rank (Region)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
variable {S : Schedule} {h p m : ℕ} {g v loopCode : T} {f : Kids.Branch N}
  {a : Region N} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

open Rank.Region (capacity scale overhead innerCount invoke inner_call)
open BitPrivateRecursiveInput (run launch)
open BitYSource.Frame (pred_run ResultBound)

def recursor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Region N) (S : Schedule) (h j : ℕ) : Kids.Branch N :=
  run rh grh execute N a.Q a.r S a.F a.bad h j

def next (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Region N) (S : Schedule) (h j : ℕ) : Kids.Branch N :=
  fun p t bits => if legalTest S.terminal S.maxLabel p
    then recursor rh grh a S h j p t bits else ret .failed bits

theorem rec_step (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Region N) (S : Schedule) (h j p : ℕ) (t : ZMod p) :
    recursor rh grh a S (h+1) j p t =
    (if p≤2^(S.atLevel (j+1)).bits then
      if p≤2^(S.atLevel (j+1)).frame.cut then recursor rh grh a S h (j+1) p t
      else transform (BitPrivateInternalInput.live rh grh execute N p a.Q a.r t.val
        (S.atLevel (j+1)).frame a.F a.bad (next rh grh a S h (j+1))) Prod.snd
    else ret .failed) := by
  unfold recursor
  rw [run]
  rfl

structure Support (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Region N) (S : Schedule) (v : T) (M W : ℕ) : Prop where
  width : a.Width M
  span : S.terminal≤M ∧ S.maxLabel≤M
  level : ∀ j ≤ N.size.size+5, ∃ z, Call v.right.right.left (num j) z M ∧ RLevel (S.atLevel j) z
  bounded : ∀ j ≤ N.size.size+5, (S.atLevel j).bits≤M ∧ FrameWidth (S.atLevel j).frame M ∧
    (S.atLevel j).frame.room≤N.size+1
  thin : ∀ h j, h+j≤N.size.size+5 → Thin (recursor rh grh a S h j) W

def stage (B : T) :=
  let r := T.outer.fst
  let f := T.outer.snd
  let c := T.arg.snd.fst
  let p := r.snd.snd.fst
  let s := r.snd.snd.snd.fst
  let bits := r.snd.snd.snd.snd
  let h := T.app predCode r.fst
  let j := T.app succCode r.snd.fst
  let g := T.mk (.literal (gate false)) (.mk h (.mk j f))
  T.branch (test p T.arg.fst) (accept (.literal failed) bits)
    (.branch (test p c.snd.snd.snd.snd.snd.fst)
      (invoke B true f.snd.fst p s c g bits) (.app f (.mk h (.mk j r.snd.snd))))

def loop (B : T) :=
  T.branch T.arg.fst (accept (.literal failed) T.arg.snd.snd.snd.snd)
    (.app (.lam (stage B)) (.app T.outer.snd.snd.snd.fst (.app succCode T.arg.snd.fst)))

def closure (B : T) (a : Region N) (v : T) := T.pair (loop B) (.pair a.header v)
def guard (B : T) (a : Region N) (v : T) (h j : ℕ) :=
  T.pair (gate false) (pair h j (closure B a v))

def move (N M : ℕ) := 2*testMax N M + 100*N.size + 1000
def step (D N M W K : ℕ) (b : BitPrivateInternalInput.Params) :=
  move N M + K + overhead N M + scale D N M W true*innerCount b +
    b.candidates*((N.size+1)*(toll N M+K))

def amount (D N M W : ℕ) (S : Schedule) : ℕ→ℕ→ℕ
  | 0,_=> 30
  | h+1,j => M + 15*N.size + 300 +
    step D N M W (amount D N M W S h (j+1)) (S.atLevel (j+1)).frame

theorem lookup (r : RSchedule S v)
    (good : on → Support rh grh a S v M W) (ok : j≤N.size.size+5) :
    ∃ z k, Call v.right.right.left (num j) z k ∧ RLevel (S.atLevel j) z ∧ (on → k≤M) := by
  by_cases h : on
  · obtain ⟨z,u,w⟩ := (good h).level _ ok
    exact ⟨_,_,u,w,fun _=>le_rfl⟩
  obtain ⟨z,u,w⟩ := r.2.2.1 j _ rfl
  obtain ⟨k,e⟩ := BitYBird.call_exists u
  exact ⟨_,_,e,w,fun paid=>False.elim (h paid)⟩

end
end BitYSource.Climb
set_option linter.hashCommand false in
#print axioms BitYSource.Climb.rec_step
