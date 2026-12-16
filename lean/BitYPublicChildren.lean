module

public import BitYFlagWord
public import BitYFlagSelect

@[expose] public section

/-! The actual positional loop asks for the predecessor result lazily.
Only a returned word requires another child. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

noncomputable def step := YPrograms.code.BitAuxiliaryPaidReport.children._f
noncomputable def handler (N : ℕ) (f ρ : T) := push f step.right.right (push (num N) step.right ρ)
noncomputable def worker (N : ℕ) (f ρ : T) := T.pair step.right.right.right (handler N f ρ)
noncomputable def hold (N : ℕ) (f ρ η : T) (n : ℕ) := delay smaller (num n) (worker N f ρ) η
noncomputable def prior (N : ℕ) (f ρ η : T) : ℕ → T
  | 0 => .nil
  | n+1 => hold N f ρ η n
noncomputable def run := (T.right^[5]) step
noncomputable def base (N : ℕ) (f ρ η : T) (n : ℕ) :=
  push (prior N f ρ η n) (.lam run) (push (num n) (.lam (.lam run)) (handler N f ρ))
noncomputable def fetch (N : ℕ) (f ρ η : T) (n : ℕ) := T.pair run (base N f ρ η n)
noncomputable def branch := run.right.left.right.right
noncomputable def bindStep := branch.right.right.right.right
noncomputable def bindCode := bindStep.right.left.right.left
noncomputable def after := bindStep.right.right.right
noncomputable def recur := after.right.right.right
noncomputable def mapper := recur.right.left.right.left
noncomputable def dispatch (N : ℕ) (f ρ η : T) (n q : ℕ) (qs : T) :=
  let e := push (.pair (num q) qs) run (base N f ρ η (n+1))
  push (hold N f ρ η n) bindStep (push qs (.lam bindStep)
    (push (num q) branch.right.right (push (num n) branch.right e)))

noncomputable def Read (N : ℕ) (g x : T) (bits : List Bool)
    (ans : OutcomeBill N (List Word)) (cap : ℕ) : Prop :=
  ∃ h i j y, Call g x h i ∧ Call h (.bits bits) (.pair (num ans.1) y) j ∧
    RReply N (RL RWord) ans.2 y ∧ i+j ≤ cap

theorem Read.mono {ans : OutcomeBill N (List Word)} (h : Read N f x bits ans i) (le : i≤j) :
    Read N f x bits ans j := by
  obtain ⟨_,_,_,_,w,t,b,s⟩ := h
  exact ⟨_,_,_,_,w,t,b,s.trans le⟩

theorem recover (N : ℕ) (f ρ η : T) (n : ℕ) :
    Call (hold N f ρ η n) .nil (fetch N f ρ η n) (15*n.size+100) := by
  cases n with
  | zero =>
    exact (BitYDelayCost.head (BitYDelayCost.stop smaller (worker N f ρ) η)
      (Call.body .lam) (Call.body .lam)).mono (by omega)
  | succ n =>
    exact (BitYDelayCost.head (BitYDelayCost.number n (worker N f ρ) η)
      (Call.body .lam) (Call.body .lam)).mono (by omega)

noncomputable def reply := T.app (.app pairCode (.literal (num 0)))
  (.app (.lam (.mk .arg (.literal .nil))) (.app (.app pairCode (index 1)) (index 0)))

theorem returning (x ρ : T) (bits : List Bool) :
    Call (.pair reply (push x (.lam reply) ρ)) (.bits bits)
      (.pair (num 0) (yes x (.bits bits))) 100 := by
  have b := within_eval% reply at (push (.bits bits) reply (push x (.lam reply) ρ)) using []
  exact Call.body (b.mono (by omega))

theorem empty (N : ℕ) (f ρ η : T) (n : ℕ) (bits : List Bool) :
    Read N (fetch N f ρ η n) .nil bits (ret (.row []) bits) 500 := by
  have a := within_eval% run at (push .nil run (base N f ρ η n)) using []
  exact ⟨_,_,_,_,Call.body a,returning _ _ _,⟨_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits bits⟩,by omega⟩

theorem exhausted (N : ℕ) (f ρ η : T) (q : ℕ) (qs : T) (bits : List Bool) :
    Read N (fetch N f ρ η 0) (.pair (num q) qs) bits (ret .failed bits) 500 := by
  have a := within_eval% run at (push (.pair (num q) qs) run (base N f ρ η 0)) using []
  exact ⟨_,_,_,_,Call.body a,returning _ _ _,⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,by omega⟩

theorem advance (N : ℕ) (f ρ η : T) (n q : ℕ) (qs : T)
    (h : Within bindStep (dispatch N f ρ η n q qs) g i) :
    Call (fetch N f ρ η (n+1)) (.pair (num q) qs) g (i+15*(n+1).size+400) := by
  let e := push (.pair (num q) qs) run (base N f ρ η (n+1))
  have a := within_eval% run at e using [BitYFlagWord.caseHigh (n:=n),h]
  exact Call.body (a.mono (by omega))

end BitYPublic.Children
#print axioms BitYPublic.Children.advance
