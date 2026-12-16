module

public import BitTapePrivateSourceChildren
public import BitYPreAuto

@[expose] public section

/-! Resume a frame after one actual trial. The current debit is applied
once, and only a failed trial resumes the frame. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYPre (pred_visit)
open MainInternalChildLoop (Outcome)
open FifthRecursiveSourceTransaction (Result)
open BitPrivateFrameInput (charge)
open MainInternalRequestLoop (Word)
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
variable {N : ℕ}

def eventState (out data K : T) := T.pair out (.pair data K)
def failed : T := .pair (.tag 0) .nil

def adjust (q flag : T) := T.branch flag q (.app predCode q)

def frameResume : T :=
  let reply := T.fst .arg
  let data := T.fst (.snd .arg)
  let ctr := data.snd
  let out := reply.snd.snd
  let K := T.snd (.snd .arg)
  let raw := T.app predCode ctr.fst
  let alg := adjust ctr.snd.fst reply.fst
  let cand := adjust ctr.snd.snd.fst reply.snd.fst
  let next := T.mk data.fst (.mk raw (.mk alg (.mk cand ctr.snd.snd.snd)))
  .branch out.fst (tagged 1 next K) (tagged 3 out K)

def frameResumeCode := T.pair frameResume .nil

theorem adjust_run {ρ Q F : T} {n f i j : ℕ} (hf : f≤1)
    (q : Within Q ρ (num n) i) (r : Within F ρ (num f) j) :
    Within (adjust Q F) ρ (num (n-f)) (i+j+15*n.size+25) := by
  rcases f with _|f
  · rw [BitXCode.num_zero] at r
    exact (r.no q).mono (by omega)
  · have e : f=0 := by omega
    subst f
    exact (r.positive (by decide : 0<1) (pred_visit q)).mono (by omega)

theorem resume_failed (req K : T) (raw alg cand room : ℕ) (z : Result N Unit)
    (hf : z.outcome=.failed) :
    Call frameResumeCode (eventState (eventTree z) (spec req (raw+1) alg cand room) K)
      (frameState (spec req raw (alg-(charge z).algebraic) (cand-(charge z).candidates) room) K)
      (15*((raw+1).size+alg.size+cand.size)+170) := by
  apply Call.body
  let e := TreeIO.frame frameResume (eventState (eventTree z) (spec req (raw+1) alg cand room) K) .nil
  have u : Within .arg e (eventState (eventTree z) (spec req (raw+1) alg cand room) K) 2 := Within.arg
  have r := u.left
  have w := u.right.left
  have ctr := w.right
  have q := pred_visit ctr.left
  rw [Nat.add_sub_cancel] at q
  obtain ⟨ha,hc⟩ := BitYSource.Frame.cost_le z
  have a := adjust_run ha ctr.right.left r.left
  have c := adjust_run hc ctr.right.right.left r.right.left
  have o := r.right.right.fst
  change Within _ _ (outTree z.outcome).left _ at o
  rw [hf] at o
  have p := w.left.mk (q.mk (a.mk (c.mk ctr.right.right.right)))
  exact (o.no (Within.mk Within.literal (p.mk u.right.right))).mono (by omega)

theorem resume_return (req K : T) (raw alg cand room : ℕ) (z : Result N Unit)
    (hf : z.outcome.failedFlag=false) :
    Call frameResumeCode (eventState (eventTree z) (spec req raw alg cand room) K)
      (returnState (outTree z.outcome) K) 40 := by
  apply Call.body
  let e := TreeIO.frame frameResume (eventState (eventTree z) (spec req raw alg cand room) K) .nil
  have u : Within .arg e (eventState (eventTree z) (spec req raw alg cand room) K) 2 := Within.arg
  have got := u.left.right.right
  have yes := Within.mk (Within.literal (y:=T.tag 3)) (got.mk u.right.right)
  have test := got.fst
  change Within _ _ (outTree z.outcome).left _ at test
  cases eq : z.outcome with
  | failed => rw [eq] at hf; contradiction
  | row w =>
    rw [eq] at test yes
    refine (test.yes yes).mono ?_
    decide
  | factor d safe =>
    rw [eq] at test yes
    refine (test.yes yes).mono ?_
    decide

def planBody : T :=
  let reply := T.fst .arg
  let data := T.fst (.snd .arg)
  let K := T.snd (.snd .arg)
  let run := reply.snd
  let a := run.fst
  let qs := run.snd
  let room := data.snd.snd.snd.snd
  let active := tagged 2 (.mk data (.mk a (.mk qs (.mk room (.literal .nil))))) K
  let alg := T.branch reply.snd (.literal (num 0)) (.literal (num 1))
  let early := T.app (.literal frameResumeCode)
    (.mk (eventExpr alg (.literal (num 0)) (.literal failed)) (.mk data K))
  .branch reply.fst early active

def planCode := T.pair planBody .nil

theorem plan_run (K : T) (a : MainInternalRequestLoop.Atom) (qs : List ℕ) (req : T)
    (raw alg cand room : ℕ) :
    let data := spec req raw alg cand room
    Call planCode (.pair (Trial.tree (.run a qs)) (.pair data K))
      (childrenState (waiting data a qs room []) K) 60 := by
  dsimp only
  apply Call.body
  have u : Within .arg (TreeIO.frame planBody (.pair (Trial.tree (.run a qs))
      (.pair (spec req raw alg cand room) K)) .nil) _ 2 := Within.arg
  have t := u.right.left
  have a₀ := u.left.right.left
  have q := u.left.right.right
  have d := t.mk (a₀.mk (q.mk (t.right.right.right.right.mk (Within.literal (y:=T.nil)))))
  exact (u.left.left.yes (Within.mk Within.literal (d.mk u.right.right))).mono (by decide)

def declined (N : ℕ) (a : Bool) : Result N Unit := ⟨⟨none,a,false,false⟩,(),.failed⟩

theorem decline_tree (N : ℕ) (a : Bool) : eventTree (declined N a)=paidEvent a.toNat 0 failed := by cases a <;> rfl

theorem won_tree (N : ℕ) (l : Bool) (out : Outcome N Word) :
    eventTree (BitYSource.Point.won l out)=paidEvent 1 1 (outTree out) := rfl

theorem plan_early (N : ℕ) (K req : T) (raw alg cand room : ℕ) (a : Bool) :
    let data := spec req (raw+1) alg cand room
    Call planCode (.pair (Trial.tree (.early a)) (.pair data K))
      (frameState (spec req raw (alg-a.toNat) cand room) K) (15*((raw+1).size+alg.size+cand.size)+220) := by
  dsimp only
  apply Call.body
  let data := spec req (raw+1) alg cand room
  let e := TreeIO.frame planBody (.pair (Trial.tree (.early a)) (.pair data K)) .nil
  have u : Within .arg e (.pair (Trial.tree (.early a)) (.pair data K)) 2 := Within.arg
  have b : Within (.branch (.snd (.fst .arg)) (.literal (num 0)) (.literal (num 1))) e (num a.toNat) 6 := by
    cases a
    · exact u.left.right.no Within.literal
    · exact u.left.right.yes Within.literal
  have h := resume_failed req K raw alg cand room (declined N a) rfl
  have aa : (charge (declined N a)).algebraic=a.toNat := by cases a <;> rfl
  have cc : (charge (declined N a)).candidates=0 := by cases a <;> rfl
  rw [decline_tree,aa,cc,Nat.sub_zero] at h
  have x := Within.mk (Within.mk b (Within.mk (Within.literal (y:=num 0)) (Within.literal (y:=failed))))
    (Within.mk u.right.left u.right.right)
  exact (u.left.left.no (h.run Within.literal x)).mono (by omega)

end BitTape.Private.Source
