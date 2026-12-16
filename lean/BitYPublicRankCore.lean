module

public import BitYPublicRankUnit

@[expose] public section

/-! Contiguous fragments of the installed rank transaction. A bound
includes constructing the closure and then applying it to this suffix. -/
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

noncomputable def program := YPrograms.code.BitAuxiliaryPaidTrial.atRank
noncomputable def start := (T.right^[13]) program
noncomputable def afterDecode := start.right.left.right
noncomputable def bonus := afterDecode.right.left.right.left
noncomputable def branches := afterDecode.right.right
noncomputable def choose := branches.right.left.right.left.right.left
noncomputable def lo := branches.right.left.right.right.right
noncomputable def hi := branches.right.right.right
noncomputable def atRat := hi.right.left.right
noncomputable def atAlg := atRat.right.left.right

noncomputable def Bound (c ρ : T) (bits : List Bool) (answer : ℕ × Option (Result N Unit × List Bool))
    (fee : ℕ) :=
  ∃ f i j y, Within c ρ f i ∧ Call f (.bits bits) (.pair (num answer.1) y) j ∧
    RRead (Drive.RResult N) answer.2 y ∧ i+j ≤ fee

variable {ans : ℕ × Option (Result N Unit × List Bool)}

theorem Bound.mono (h : Bound c ρ bits ans i) (le : i≤j) : Bound c ρ bits ans j := by
  obtain ⟨_,_,_,_,w,t,b,s⟩ := h
  exact ⟨_,_,_,_,w,t,b,s.trans le⟩

theorem push_run (ev : Within a ρ x i) (next : Bound b (push x b ρ) bits ans j) :
    Bound (.app (.lam b) a) ρ bits ans (i+j+2) := by
  obtain ⟨_,_,_,_,w,t,b,s⟩ := next
  exact ⟨_,_,_,_,Within.app .lam ev w,t,b,by omega⟩

theorem bonus_run (ev : Within a ρ (num n) i) (next : Bound b ρ bits ans j) :
    Bound (.app (.app bonus a) b) ρ bits (n+ans.1,ans.2)
      (i+j+15*n.size+64*ans.1.size+100) := by
  obtain ⟨f,p,q,y,w,t,h,s⟩ := next
  let cap := push f bonus.right.right (push (num n) bonus.right ρ)
  let body := bonus.right.right.right
  let env := push (.bits bits) body cap
  let inner := body.right.left.right
  let env' := push (.pair (num ans.1) y) inner env
  have run := t.run (idx 1 f (env:=env) rfl) (idx 0 (.bits bits) (env:=env) rfl)
  have r := idx 0 (.pair (num ans.1) y) (env:=env') rfl
  have sum := add_apply (idx 3 (num n) (env:=env') rfl) (Within.app .lam r Within.arg.left)
  have app := Within.app (Within.app Within.lam sum Within.lam)
    (Within.app .lam r Within.arg.right) (Within.outer.left.mk Within.arg)
  have closure : Within (.app (.app bonus a) b) ρ (.pair body cap) (i+p+5) :=
    (Within.app (.app .lam ev .lam) w .lam).mono (by omega)
  refine ⟨_,_,_,_,closure,Call.body (Within.app .lam run app),h,?_⟩
  omega

noncomputable def branch (x : T) := T.app (.app (.app choose x) (.lam lo)) (.lam hi)

theorem some_branch (ev : Within a ρ (.pair x .nil) i)
    (next : Bound hi (push x hi ρ) bits ans j) :
    Bound (branch a) ρ bits ans (i+j+300) := by
  obtain ⟨f,p,q,y,w,t,h,s⟩ := next
  have run := within_eval% (branch a) at ρ using [ev,w]
  exact ⟨_,_,_,_,run,t,h,by omega⟩

theorem recover (ev : Within (.app c (.literal x)) ρ z i) :
    ∃ f p q, Within c ρ f p ∧ Call f x z q ∧ p+q ≤ i := by
  obtain ⟨_,h,d⟩ := ev
  cases d with
  | app w v t =>
    cases v
    exact ⟨_,_,_,exact_cost w,Call.body (exact_cost t),by omega⟩

theorem none_branch (ev : Within a ρ .nil i) (N : ℕ) (bits : List Bool) :
    Bound (branch a) ρ bits (ret (BitAuxiliaryTrialCursor.failed N) bits) (i+400) := by
  have total := within_eval% (T.app (branch a) (.literal (.bits bits))) at ρ using [ev]
  let reject : T := .pair (.pair .nil (.pair .nil (.pair .nil (.pair .nil .nil))))
    (.pair .nil (.pair (.pair (.tag 0) .nil) .nil))
  have total' : Within (.app (branch a) (.literal (.bits bits))) ρ
      (.pair (num 0) (.pair (.pair reject (.bits bits)) .nil)) (i+400) := total.mono (by omega)
  obtain ⟨_,_,_,w,h,l⟩ := recover total'
  exact ⟨_,_,_,_,w,h,⟨_,rfl,_,_,rfl,⟨⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,⟨rfl,trivial⟩,trivial⟩,
    bool_bits bits⟩,l⟩

end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.none_branch
