module

public import BitYSourceCommit
public import BitYFlagAcceptRate
public import BitYPublicRaw

@[expose] public section

/-! The common point program for source and internal transactions.
Every completed native report has a factor bound and no gcd field. -/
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

structure Params (N : ℕ) where
  p : ℕ
  y : ℕ
  Y : ℕ
  base : ℕ
  room : ℕ
  fast : Bool
  live : Bool
  bad : ℤ
  child : Kids.Branch N
  g : T

structure Task (N : ℕ) extends Params N where
  v : ℕ×ℕ
  a : ℕ
  b : ℕ

def params (s : Params N) :=
  T.pair (num N) (.pair (num s.p) (.pair (num s.y) (.pair (num s.Y) (.pair (num s.base)
    (.pair (num s.room) (.pair (.bit s.fast) (.pair (.bit s.live) (.pair (integer s.bad) s.g))))))))

def data (s : Task N) (bits : List Bool) :=
  T.pair (params s.toParams) (.pair (encode s.v) (.pair (num s.a) (.pair (num s.b) (.bits bits))))

structure Ready (on : Prop) (s : Task N) (M W K : ℕ) : Prop where
  calls : Kids.Ready on s.child s.g W K
  bad : on → s.bad.natAbs.size≤N.size^3+1
  room : on → s.room≤N.size+1
  width : on → s.v.1.size+s.v.2.size≤M

def proper (N : ℕ) (s : Report) := GoodReport (3*N.size+1) s ∧ s.gcdInput=none

theorem proper_clean (h : proper N rat) : reportedFactor N rat=none := by
  simp only [reportedFactor,h.2]

theorem report_ok (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fast : Bool) (N base target a : ℕ) :
    Yields (BitYSource.read rh grh fast N base target a) (proper N) := by
  intro s bits t hit
  cases fast
  · refine ⟨BitYSparse.rational_ok rh grh BitCantorBudgetedTrial.execute N target a _ (by omega)
      _ _ _ hit,?_⟩
    simp only [BitYSource.read,Bool.false_eq_true,ite_false,BitPrivateReportInput.rational] at hit
    split at hit
    · unfold transform thenRead at hit
      split at hit
      · contradiction
      · cases Option.some.inj hit
        rfl
    · cases Option.some.inj hit
      rfl
  · refine ⟨BitYSparse.combined_ok rh grh BitCantorBudgetedTrial.execute N base target a _ (by omega)
      _ _ _ hit,?_⟩
    simp only [BitYSource.read,ite_true,combined] at hit
    split at hit
    · unfold transform thenRead at hit
      split at hit
      · contradiction
      · cases Option.some.inj hit
        rfl
    · cases Option.some.inj hit
      rfl

namespace Task
variable (s : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
def first := BitYSource.read rh grh false N s.base s.y s.a
def second : Input Report :=
  if s.live then BitYSource.read rh grh s.fast N s.base s.Y s.b else ret (empty s.b s.Y)

theorem second_ok : Yields (s.second rh grh) (proper N) := by
  unfold second
  split
  · exact report_ok _ _ _ _ _ _ _
  · exact Yields.pure ⟨BitYSparse.empty_report (by omega) _ _,rfl⟩

def children := BitPrivateChildrenInput.descend s.base s.room s.bad s.child s.v
def play (localFrame : Bool) (bits : List Bool) :=
  applyFrame localFrame (run N s.p s.y s.Y s.a s.b s.v (s.first rh grh)
    (s.second rh grh) s.children bits)

def post (localFrame : Bool) (rat : Report) (u : Option (Report × List Bool)) : Event N :=
  applyFrame localFrame (match u with
    | none=>none
    | some (alg,t)=>afterAlg N s.p s.Y s.b s.v rat alg s.children t)

def middle (localFrame : Bool) (u : Option (Report × List Bool)) : Event N :=
  applyFrame localFrame (match u with
    | none=>none
    | some (rat,t)=>afterRat N s.p s.y s.Y s.a s.b s.v rat (s.second rh grh) s.children t)

theorem win (localFrame : Bool) (rat : Report) (h : proper N alg)
    (eq : acceptTest s.Y s.b alg.factors=true) (bits : List Bool) :
    s.post localFrame rat (some (alg,bits)) =
      accepted localFrame s.p s.v rat alg (Kids.flat s.base s.room s.bad s.child s.v alg bits) := by
  simp only [post,afterAlg,proper_clean h,eq,ite_true]
  refine Eq.trans ?_ (accepted_exact localFrame s.p s.v rat alg (s.children alg bits))
  unfold transform thenRead
  cases s.children alg bits with
  | none => rfl
  | some p => cases p; rfl

theorem trial (localFrame : Bool) (h : proper N rat)
    (eq : acceptTest s.y s.a rat.factors=true) (bits : List Bool) :
    s.middle rh grh localFrame (some (rat,bits)) =
      s.post localFrame rat (s.second rh grh bits) := by
  simp only [middle,post,afterRat,proper_clean h,eq,ite_true,thenRead]
  cases s.second rh grh bits <;> rfl

theorem start (localFrame : Bool) (h : rawTest s.v=true) (bits : List Bool) :
    s.play rh grh localFrame bits = s.middle rh grh localFrame (s.first rh grh bits) := by
  simp only [play,middle,run,h,ite_true,thenRead]
  cases s.first rh grh bits <;> rfl

end Task

end
end BitYSource.Point
set_option linter.hashCommand false in
#print axioms BitYSource.Point.Task.win
