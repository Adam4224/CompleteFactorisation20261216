module

public import BitYPublicRankCore

@[expose] public section

/-! Inputs and concrete lexical environments for the paid rank
transaction. Expenses for the two point arguments are charged only when
the binary rank decoder selects a valid point. -/
noncomputable section
namespace BitYPublic.Transaction
open BitXCode BitYCost BitYPre
open BitXCode (index)
open BitYSparseCode (idx push)
open BitPublicPaidPivot
open BitPrivateBudgetedRank (Strip width floorUnitPrice)
open Floor.Strip (RStrip)
open AuxiliaryExecutedFrame (Mode)
open Mounted (RMode Child)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (atRank)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
variable {s : Strip} {m : Mode} {a b c x y z t u ρ : T} {i j k l n q r : ℕ}
open FifthRecursiveSourceTransaction (Result)
open Floor.Rank (decoded rep encode decode_fast price)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidPoint (extra)
variable {N rank W K : ℕ} {f g e : T} {bits : List Bool}

structure Request where
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  fee : ℕ
  N : ℕ
  y : ℕ
  Y : ℕ
  s : Strip
  m : Mode
  d : ℕ
  F : FieldIncidences.Form d
  bad : ℤ
  child : Child N
  rank : ℕ
  t : T
  u : T
  v : T
  g : T
  strip : RStrip s t
  mode : RMode m u

namespace Request
variable (p : Request)
noncomputable def env (ρ : T) := Arguments.put [.nil,.nil,num p.fee,num p.N,num p.y,num p.Y,p.t,p.u,
    num p.d,p.v,integer p.bad,p.g,num p.rank] program ρ
noncomputable def data : Floor.Rank.Input := ⟨p.s.q,p.s.M,p.s.V,p.s.Q,p.s.r,p.s.slope,p.rank⟩
noncomputable def out := decoded p.data
noncomputable def next (ρ : T) := push (rep p.out) afterDecode (p.env ρ)
noncomputable def inner (ρ : T) (v : ℕ × ℕ) := push (encode v) hi (p.next ρ)
noncomputable def rat (v : ℕ × ℕ) := BitAuxiliaryPaidTrial.rationalArg p.m.tag p.s.Q p.s.r v
noncomputable def alg (v : ℕ × ℕ) := BitAuxiliaryPaidTrial.algebraicArg p.m.parent p.F v
noncomputable def scope (ρ : T) (v : ℕ × ℕ) :=
  push (num (p.alg v)) atAlg (push (num (p.rat v)) atRat (p.inner ρ v))

noncomputable def answer := atRank p.rh p.grh p.fee p.N p.y p.Y p.s p.m p.F p.bad p.child p.rank

noncomputable def atPoint (v : ℕ × ℕ) :=
  BitAuxiliaryPaidPoint.point p.fee p.N p.m.prime p.y p.Y (p.rat v) (p.alg v) v
    (BitAuxiliaryPaidReport.report p.rh p.grh p.fee p.N p.y (p.rat v))
    (BitAuxiliaryPaidReport.report p.rh p.grh p.fee p.N p.Y (p.alg v))
    (BitAuxiliaryPaidReport.descend p.y (p.N.size+1) p.bad p.child v)
noncomputable def selected : Pay (Result p.N Unit) :=
  match p.out.1 with
  | none => ret (BitAuxiliaryTrialCursor.failed p.N)
  | some v => p.atPoint v

noncomputable def localPrice (W K : ℕ) (v : ℕ×ℕ) :=
  Arguments.rationalPrice p.s.Q p.s.r v.1 v.2 + Arguments.algebraicPrice p.d W K v.1 v.2 + 900

noncomputable def argPrice (W K : ℕ) :=
  match p.out.1 with
  | none => 0
  | some v => p.localPrice W K v

theorem decode_run (ρ : T) :
    Within start.right.right (p.env ρ) (rep p.out) (price decode_fast p.data+180) := by
  have s := idx 6 p.t (env:=p.env ρ) rfl
  have a0 := Within.app .lam s (Within.arg.fst)
  rw [show p.t.left=num p.s.q from p.strip.1] at a0
  have a1 := Within.app .lam s (Within.arg.snd.fst)
  rw [show p.t.right.left=num p.s.M from p.strip.2.1] at a1
  have a2 := Within.app .lam s (Within.arg.snd.snd.fst)
  rw [show p.t.right.right.left=num p.s.V from p.strip.2.2.1] at a2
  have a3 := Within.app .lam s (Within.arg.snd.snd.snd.fst)
  rw [show p.t.right.right.right.left=num p.s.Q from p.strip.2.2.2.1] at a3
  have a4 := Within.app .lam s (Within.arg.snd.snd.snd.snd.fst)
  rw [show p.t.right.right.right.right.left=num p.s.r from p.strip.2.2.2.2.1] at a4
  have a5 := Within.app .lam s (Within.arg.snd.snd.snd.snd.snd.fst)
  rw [show p.t.right.right.right.right.right.left=num p.s.slope from p.strip.2.2.2.2.2.1] at a5
  have run := Floor.Rank.counted decode_fast a0 a1 a2 a3 a4 a5
    (idx 0 (num p.rank) (env:=p.env ρ) rfl)
  exact run.mono (by unfold data; omega)

theorem args_run (coef : ∀ l : Fin (p.d+1), Call p.v (num l.val) (integer (p.F l)) K)
    (width : ∀ l, (p.F l).natAbs.size ≤ W) (ρ : T) (v : ℕ × ℕ)
    (rest : Bound atAlg (p.scope ρ v) bits (p.atPoint v bits) i) :
    Bound hi (p.inner ρ v) bits (p.atPoint v bits) (p.localPrice W K v+i) := by
  let e := p.inner ρ v
  let d := push (num (p.rat v)) atRat e
  have ta := tag_counted p.mode (idx 7 p.u (env:=e) rfl)
  have pa := parent_counted p.mode (idx 8 p.u (env:=d) rfl)
  have s := idx 8 p.t (env:=e) rfl
  have Q := Within.app .lam s Within.arg.snd.snd.snd.fst
  have r := Within.app .lam s Within.arg.snd.snd.snd.snd.fst
  rw [show p.t.right.right.right.left=num p.s.Q from p.strip.2.2.2.1] at Q
  rw [show p.t.right.right.right.right.left=num p.s.r from p.strip.2.2.2.2.1] at r
  have h := Arguments.rational_counted ta Q r (idx 0 (.pair (num v.1) (num v.2)) (env:=e) rfl)
  have a := Arguments.algebraic_counted coef width (idx 7 (num p.d) (env:=d) rfl)
    pa (idx 6 p.v (env:=d) rfl) (idx 1 (.pair (num v.1) (num v.2)) (env:=d) rfl)
  exact (push_run h (push_run a rest)).mono (by unfold localPrice; omega)

end Request
end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.Request.args_run
