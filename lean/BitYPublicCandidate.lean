module

public import BitYPublicCommit

@[expose] public section

/-! The success flag and complete attempt packet emitted by the actual
commit callback, preserving either failure, a word, or a proper divisor. -/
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
open FifthRecursiveSourceTransaction (Result)
open Floor.Rank (encode)

noncomputable def finishCode := YPrograms.code.BitAuxiliaryPaidPoint.afterAlg
noncomputable def onNone := ((T.right^[9]) finishCode).right.right.right.right.right
noncomputable def accept := onNone.right.right.right
noncomputable def callback := accept.right.right.right
noncomputable def mark := callback.right.left.right
noncomputable def mapper := accept.right.left.right.left

variable {N p : ℕ} {r s : Report} {v : ℕ × ℕ} {o : Outcome N (List Word)}

def packet (out : Outcome N Word) : Result N Unit :=
  ⟨⟨none,true,true,!out.failedFlag⟩,(),out⟩

theorem marked {out : Outcome N Word} (h : OutcomeR N RWord out z) (e : T) :
    ∃ w, Within mark (push z mark e) w 500 ∧ Drive.RResult N (packet out) w := by
  cases out with
  | failed =>
    have run := within_eval% mark at (push z mark e) using
      [Transaction.tag_read (show z.left=.tag 0 from h.1)]
    exact ⟨_,run.mono (by omega),⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,h,trivial⟩
  | row ws =>
    have run := within_eval% mark at (push z mark e) using
      [Transaction.tag_read (show z.left=.tag 1 from h.1)]
    exact ⟨_,run.mono (by omega),⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,h,trivial⟩
  | factor d hp =>
    have run := within_eval% mark at (push z mark e) using
      [Transaction.tag_read (show z.left=.tag 2 from h.1)]
    exact ⟨_,run.mono (by omega),⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,h,trivial⟩

def result (p : ℕ) (v : ℕ×ℕ) (rat alg : Report) (o : Outcome N (List Word)) :=
  packet (sourceCommit N p v rat alg o)

structure Saved (N p : ℕ) (v : ℕ×ℕ) (x y f ρ : T) : Prop where
  modulus : Within (index 8) ρ (num N) 18
  prime : Within (index 7) ρ (num p) 16
  point : Within (index 4) ρ (encode v) 10
  rat : Within (index 3) ρ x 8
  alg : Within (index 2) ρ y 6
  children : Within (index 1) ρ f 4

theorem saved (fee N p Y b : ℕ) (v : ℕ×ℕ) (x y f ρ : T) :
    Saved N p v x y f (push .nil onNone
      (Arguments.put [num fee,num N,num p,num Y,num b,encode v,x,y,f] finishCode ρ)) :=
  ⟨idx 8 _ rfl,idx 7 _ rfl,idx 4 _ rfl,idx 3 _ rfl,idx 2 _ rfl,idx 1 _ rfl⟩

theorem up {i : ℕ} (h : Within (index i) ρ x (2*i+2)) (z : T) :
    Within (index (i+1)) (push z callback ρ) x (2*i+4) := by
  have a := idx i (((fun t : T => t.right.right)^[i] ρ).left) (env:=ρ) rfl
  obtain rfl := BitYProbeCount.evaluation_unique h.value a.value
  exact idx (i+1) _ rfl

theorem callback_run (env : Saved N p v x y f ρ) (hr : RReport r x) (hs : RReport s y)
    (ho : OutcomeR N (RL RWord) o z) :
    ∃ w, Call (.pair callback ρ) z w (charge o+620) ∧ Drive.RResult N (result p v r s o) w := by
  let e := push z callback ρ
  obtain ⟨w,h,hw⟩ := counted hr hs ho (up env.modulus z) (up env.prime z)
    (up env.point z) (up env.rat z) (up env.alg z) (idx 0 z (env:=e) rfl)
  obtain ⟨u,g,t⟩ := marked hw e
  exact ⟨u,Call.body ((Within.app .lam h g).mono (by omega)),t⟩

end BitYPublic.Commit
#print axioms BitYPublic.Commit.callback_run
