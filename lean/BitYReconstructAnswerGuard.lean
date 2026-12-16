module

public import BitYReconstructFieldInput
public import BitYReconstructGuard
public import BitYReconstructApplyRoot

@[expose] public section

/-! The recovery circuit is dormant until both unit tests pass. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitYFeasible (Small)
open BitPublicModularClock (unitTicks)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000
open BitPublicModularClock (answerRun guardRun evaluateRun)
open BitPublicLiftClock (recoverRun)
open BitYScalar (optionTree)
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock (Run)
open MainInternalChildLoop (Outcome)
open NativePrimeInstructionClock (gcdMeter)
variable {A n B H i j k l u v : ℕ} {m δ d : ZMod n}
  {low p q : Word} {recov : T → T → T → T} {budget : ℕ → ℕ}
  {M N P L V X ρ f : T}


def Recovers (recov : T → T → T → T) (budget : ℕ → ℕ) : Prop :=
  ∀ {M L P ρ : T} {a B i j k : ℕ} {low p : Word},
    Within M ρ (num a) i → Within L ρ (wordTree low) j →
    Within P ρ (wordTree p) k → p.length≤low.length → low.length+1≤B →
    (recoverRun a low p).2.size≤B →
    Within (recov M L P) ρ (runTree (optionTree wordTree) (recoverRun a low p))
      (i+j+k+budget B*(recoverRun a low p).2)

namespace Answer

abbrev Target (n : ℕ) := Run (Outcome n (ZMod n))
abbrev encode (n : ℕ) := runTree (outcomeTree (residue n) (n:=n))

theorem delay (big : 1<n)
    (result : Target n) (ha : Within M ρ (num A) i) (hn : Within N ρ (num n) j)
    (hv : Within V ρ (residue n d) k) (hc : Within X ρ f l)
    (fit : (guardRun A d (fun _=>result)).2.size≤B)
    (success : result.2.size≤B → Call f .nil (encode n result) (u+H*(result.2+1))) :
    Within (guardCode M N V X) ρ (encode n (guardRun A d (fun _=>result)))
      (i+j+k+l+guardLocal A n B+(u+H*((guardRun A d (fun _=>result)).2+1))) := by
  have tail (good : (gcdMeter d.val n).1=1) : result.2 ≤ (guardRun A d (fun _=>result)).2 := by
    simp only [guardRun,good,ite_true]
    exact Nat.le_add_left _ _
  apply (guard_counted big (residue n) (fun _=>result) ha hn hv hc fit
    (fun good=>success ((Nat.size_le_size (tail good)).trans fit))).mono
  split
  · rename_i good
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (tail good))) _) _
  · omega

def last (A : ℕ) (low p : Word) (m δ d : ZMod n) :=
  applyRoot A m δ d (recoverRun A low p)
def inner (A : ℕ) (low p : Word) (m δ d : ZMod n) :=
  guardRun A d (fun _ => last A low p m δ d)
def checks (A : ℕ) (low p : Word) (m δ d : ZMod n) :=
  guardRun A δ (fun _ => inner A low p m δ d)

def finish (recov : T → T → T → T) : T :=
  let y := T.outer.snd.snd.fst
  let x := y.fst
  applyRootCode x.fst x.snd.fst x.snd.snd.snd.snd.snd y.snd.fst.fst y.snd.snd.fst
    (recov x.fst x.snd.snd.fst x.snd.snd.snd.fst)

def second (recov : T → T → T → T) : T :=
  let y := T.outer.fst
  guardCode y.fst.fst y.fst.snd.fst y.snd.snd.fst (finish recov).lam

def first (recov : T → T → T → T) : T :=
  guardCode T.arg.fst.fst T.arg.fst.snd.fst T.arg.snd.fst.fst (second recov).lam

def bundle (A : ℕ) (low p q : Word) (m δ d : ZMod n) (u v : ℕ) :=
  T.pair (Field.input A n low p q m)
    (.pair (.pair (residue n δ) (num u)) (.pair (residue n d) (num v)))

def extra (A n B C : ℕ) := C+applyRootWork (A.size+n.size+B)

theorem finish_run (ok : Recovers recov budget) (big : 1<n) (len : p.length≤low.length)
    (width : low.length+1≤B) (fit : (last A low p m δ d).2.size≤B)
    (q : Word) (u v : ℕ) (ρ : T) :
    Call (.pair (finish recov) (push .nil (second recov)
      (push (bundle A low p q m δ d u v) (first recov) ρ))) .nil
      (encode n (last A low p m δ d)) (130+extra A n B (budget B)*((last A low p m δ d).2+1)) := by
  have arg := Within.outer (x:=T.nil) (f:=finish recov)
    (ρ:=push .nil (second recov) (push (bundle A low p q m δ d u v) (first recov) ρ))
  have x := arg.right.right.left.left
  have y := arg.right.right.left.right
  have inc : (recoverRun A low p).2 ≤ (last A low p m δ d).2 := applyRoot_le _ _ _ _ _
  have recover := ok x.left x.right.right.left x.right.right.right.left len width
    ((Nat.size_le_size inc).trans fit)
  apply Call.body
  apply (apply_root_counted (m:=m) (delta:=δ) (den:=d) (recovery:=recoverRun A low p) big fit
    x.left x.right.left x.right.right.right.right.right y.left.left y.right.left recover).mono
  unfold extra
  rw [Nat.add_mul]
  have a := Nat.mul_le_mul_left (budget B) (inc.trans (Nat.le_succ _))
  have b := Nat.mul_le_mul_left (applyRootWork (A.size+n.size+B))
    (Nat.succ_le_succ (Nat.sub_le (last A low p m δ d).2 (recoverRun A low p).2))
  unfold last at *
  simp only [Nat.succ_eq_add_one] at a b
  omega

theorem second_run (ok : Recovers recov budget) (big : 1<n) (len : p.length≤low.length)
    (width : low.length+1≤B) (fit : (inner A low p m δ d).2.size≤B)
    (q : Word) (u v : ℕ) (ρ : T) :
    Call (.pair (second recov) (push (bundle A low p q m δ d u v) (first recov) ρ)) .nil
      (encode n (inner A low p m δ d))
      (170+guardLocal A n B+extra A n B (budget B)*((inner A low p m δ d).2+1)) := by
  have arg := Within.outer (x:=T.nil) (f:=second recov)
    (ρ:=push (bundle A low p q m δ d u v) (first recov) ρ)
  apply Call.body
  apply (delay big (last A low p m δ d) arg.left.left.left arg.left.left.right.left
    arg.left.right.right.left (.lam (p:=finish recov)) fit
    (fun h=>finish_run ok big len width h q u v ρ)).mono
  unfold inner
  omega

theorem checks_run (ok : Recovers recov budget) (big : 1<n) (len : p.length≤low.length)
    (width : low.length+1≤B) (fit : (checks A low p m δ d).2.size≤B)
    (q : Word) (u v : ℕ) (ρ : T) :
    Within (first recov) (push (bundle A low p q m δ d u v) (first recov) ρ)
      (encode n (checks A low p m δ d))
      (200+2*guardLocal A n B+extra A n B (budget B)*((checks A low p m δ d).2+1)) := by
  have arg := Within.arg (x:=bundle A low p q m δ d u v) (f:=T.pair (first recov) ρ)
  apply (delay big (inner A low p m δ d) arg.left.left arg.left.right.left
    arg.right.left.left (.lam (p:=second recov)) fit
    (fun h=>second_run ok big len width h q u v ρ)).mono
  unfold checks
  omega

end Answer
end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.Answer.checks_run
