module

public import BitYSourcePoint

@[expose] public section

/-! The algebraic response opens the child list exactly on a successful
acceptance test, retaining both actual words and the original tape. -/
namespace BitYSource.Point
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame input_eq)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report reject)
open FifthRecursiveSourceTransaction (Result)
open BitPrivatePointInput (rawTest acceptTest)
open BitYSource.Frame (Event expense retain)
open Floor.Rank (encode)
open BitYPre (indexed)
open BitYSparse (GoodReport)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N p a b y Y base m i j k l n W M K A C : ℕ} {rat alg : Report}
  {ρ d e g x t : T} {on inner : Prop} {bits : List Bool} {v : ℕ×ℕ}
  {f : Kids.Branch N} {bad : ℤ} {localFrame : Bool}

variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
open BitPrivateReportInput (rational combined empty)
open BitPrivatePointInput (run afterRat afterAlg reportedFactor)
open BitYSparse (Yields)

open BitYFlagAccept (measured limit)
variable {s : Task N} {B : T} {fee : ReportFee}

def Receipt (on : Prop) (p ρ : T) (u : Event N) (L : ℕ) : Prop :=
  ∃ y i, Within p ρ y i ∧ retain u y ∧ (on → i≤L)

def declined (N : ℕ) (alg : Bool) (bits : List Bool) : Event N :=
  some (⟨⟨none,alg,false,false⟩,(),.failed⟩,bits)

def decline (alg : Bool) (t : T) :=
  T.mk (.literal (num (CommonField.flag alg))) (.mk (.literal (num 0))
    (accept (.literal failed) t))

theorem decline_run (alg : Bool) (h : Within t ρ (.bits bits) i) :
    Receipt on (decline alg t) ρ (declined N alg bits) (i+8) := by
  refine ⟨_,_,Within.mk .literal (.mk .literal (accept_run .literal h)),?_,fun _=>by omega⟩
  exact ⟨_,rfl,rfl,trivial⟩

theorem none_frame : applyFrame localFrame (N:=N) none = none := by
  cases localFrame <;> rfl

theorem refuse (h : proper N alg) (eq : acceptTest s.Y s.b alg.factors=false) :
    s.post localFrame rat (some (alg,bits)) = declined N true bits := by
  simp only [Task.post,afterAlg,proper_clean h,eq,Bool.false_eq_true,ite_false]
  cases localFrame <;> rfl

def select (P V R S : T) := T.app (.app (.app P V) R) S.fst
def content (r : T) := T.fst (.fst r)
def commit (l : Bool) := save l (index 3).fst.snd.fst (index 3).snd.fst
  (content (index 2)) (content (index 1))

def openChildren (l : Bool) :=
  let h := (index 2).fst.snd.snd.snd.snd
  let get := Kids.term h.fst h.snd.snd.snd.snd.fst (content .arg) h.snd.fst
    h.snd.snd.snd.snd.snd (index 2).snd.fst (tail .arg)
  T.app (.lam (commit l)) get

def post (l : Bool) :=
  let p := index 2
  let check := select BitYFlagAccept.code p.fst.snd.snd.snd.fst p.snd.snd.snd.fst (content .arg)
  T.branch .arg (.literal .nil) (.branch check (decline true (tail .arg)) (openChildren l))

def phase (N M W : ℕ) := limit (3*N.size+1) + Kids.cost N M W + 320
def child (N K : ℕ) := (N.size+1)*K

theorem finish (ok : Ready on s M W K) (good : proper N alg) (r : RReport rat d)
    (h : RReport alg e) (localFrame : Bool) (rest : List Bool)
    (u w : T) (v₀ : List Bool) :
    Receipt on (openChildren localFrame)
      (frame (yes e (.bits bits)) (post localFrame)
        (frame (yes d (.bits rest)) u (frame (data s v₀) w ρ)))
      (accepted localFrame s.p s.v rat alg (Kids.flat s.base s.room s.bad s.child s.v alg bits))
      (Kids.cost N M W + 280 + child N K) := by
  let env := frame (yes e (.bits bits)) (post localFrame)
    (frame (yes d (.bits rest)) u (frame (data s v₀) w ρ))
  have a : Within .arg env (yes e (.bits bits)) 2 := .arg
  have v := indexed 2 (ρ:=env) (x:=data s v₀) rfl
  have root := v.left.right.right.right.right
  obtain ⟨out,j,ev,rep,bd⟩ := Kids.descend_run ok.calls good.1 h ok.bad ok.width ok.room
    root.left root.right.right.right.right.left a.left.left root.right.left
    root.right.right.right.right.right v.right.left (tail_run a)
  let mid := frame out (commit localFrame) env
  have q := indexed 3 (ρ:=mid) (x:=data s v₀) rfl
  have m := indexed 2 (ρ:=mid) (x:=yes d (.bits rest)) rfl
  have n := indexed 1 (ρ:=mid) (x:=yes e (.bits bits)) rfl
  obtain ⟨z,run,ret⟩ := save_run localFrame q.left.right.left q.right.left m.left.left
    n.left.left r h rep Within.arg
  refine ⟨_,_,Within.app .lam ev run,ret,fun paid=>?_⟩
  have a₀ := bd paid
  unfold child
  omega

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.finish
