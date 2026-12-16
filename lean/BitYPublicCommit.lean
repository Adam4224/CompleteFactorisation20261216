module

public import BitYPublicFlatten
public import BitYPublicRaw

@[expose] public section

/-! Count the source commitment in the actual emitted public
transaction. Only a returned row opens the flatten computation. -/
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
noncomputable def code := YPrograms.code.FifthRecursiveSourceExecution.sourceCommit
noncomputable def body := (T.right^[6]) code
noncomputable def rowBody := body.right.right.right

def charge {N : ℕ} : Outcome N (List Word) → ℕ
  | .row ws => price ws+600
  | _ => 600

variable {N p : ℕ} {r s : Report} {v : ℕ × ℕ} {o : Outcome N (List Word)}

theorem commit_body (hr : RReport r x) (hs : RReport s y)
    (ho : OutcomeR N (RL RWord) o z) (p : ℕ) (v : ℕ × ℕ) (ρ : T) :
    let env := Arguments.put [num N,num p,Floor.Rank.encode v,x,y,z] code ρ
    ∃ w, Within body env w (charge o-20) ∧ OutcomeR N RWord (sourceCommit N p v r s o) w := by
  intro env
  cases o with
  | failed =>
    have h := within_eval% body at env using [Transaction.tag_read (show z.left=.tag 0 from ho.1)]
    exact ⟨_,h.mono (by simp only [charge]; omega),rfl,trivial⟩
  | factor d h =>
    have ev := within_eval% body at env using [Transaction.tag_read (show z.left=.tag 2 from ho.1)]
    exact ⟨_,ev.mono (by simp only [charge]; omega),rfl,ho.2.1,rfl,trivial⟩
  | row ws =>
    have repr : RL RWord ws z.right.left := ho.2.1
    let e := push z.right.left rowBody env
    obtain ⟨t,rt,h⟩ := flat_run repr (idx 0 z.right.left (env:=e) rfl)
    have ev := within_eval% body at env using [Transaction.tag_read (show z.left=.tag 1 from ho.1),h]
    refine ⟨_,ev.mono (by simp only [charge]; omega),rfl,?_,trivial⟩
    exact ⟨_,_,rfl,⟨rfl,⟨_,_,rfl,rfl,rfl⟩,hr.1,hs.1,trivial⟩,rt⟩

theorem counted {A B C D E F : T} {i j k l m n : ℕ}
    (hr : RReport r x) (hs : RReport s y) (ho : OutcomeR N (RL RWord) o z)
    (h0 : Within A ρ (num N) i) (h1 : Within B ρ (num p) j)
    (h2 : Within C ρ (Floor.Rank.encode v) k) (h3 : Within D ρ x l)
    (h4 : Within E ρ y m) (h5 : Within F ρ z n) :
    ∃ w, Within (.app (.app (.app (.app (.app (.app code A) B) C) D) E) F) ρ w
      (i+j+k+l+m+n+charge o) ∧ OutcomeR N RWord (sourceCommit N p v r s o) w := by
  obtain ⟨w,h,hw⟩ := commit_body hr hs ho p v ρ
  have pos : 20 ≤ charge o := by cases o <;> simp only [charge] <;> omega
  exact ⟨w,(Within.app (.app (.app (.app (.app (.app .lam h0 .lam) h1 .lam)
    h2 .lam) h3 .lam) h4 .lam) h5 h).mono (by omega),hw⟩

end BitYPublic.Commit
#print axioms BitYPublic.Commit.counted
