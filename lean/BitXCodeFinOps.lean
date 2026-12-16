module

public import BitXCodeFin
public import BitXCodeNatRec
public import Mathlib.Data.Fin.SuccPred

@[expose] public section

/-! Induction uses the same binary decrement routine as Nat.rec.
The bound appears only in the semantic proof. -/
namespace BitXCode
set_option autoImplicit false
universe u

theorem fin_induction (n : ℕ) {M : Fin (n+1) → Sort u} (Q : ∀ i, Rel (M i)) (ρ : T) :
    Realizes (Arrow (Q 0) (fun _=>Arrow (Arrow (RF n) (fun i=>
      Arrow (Q i.castSucc) (fun _=>Q i.succ))) (fun _=>Arrow (RF (n+1)) Q)))
      (@Fin.induction n M) natRecCode ρ := by
  apply Realizes.lam
  intro init x hx
  apply Realizes.lam
  intro step y hy
  apply Realizes.lam
  rintro i z rfl
  induction i using Fin.induction with
  | zero =>
    refine ⟨x,?_,hx⟩
    exact .no .arg (Eval.left (Eval.right (Eval.right .outer)))
  | succ i ih =>
    obtain ⟨prev,eval,hprev⟩ := ih
    obtain ⟨g,applyStep,hg⟩ := hy i (num i.val) rfl
    obtain ⟨v,applyPrev,hv⟩ := hg _ prev hprev
    refine ⟨v,?_,hv⟩
    have dec {c : T} : Eval (.app predCode .arg) (.pair (num (i.val+1)) c) (num i.val) := by
      simpa only [Nat.add_sub_cancel] using pred_eval (Eval.arg (x:=num (i.val+1)) (f:=c))
    exact Eval.positive .arg (Nat.succ_pos i.val)
      (applyPrev.run (applyStep.run (Eval.left .outer) dec) (.app .self dec eval))

def finSuccAboveCode : T :=
  .lam (.lam (.branch (.app (.app ltCode .arg) (.fst .outer)) (.app succCode .arg) .arg))

theorem fin_succAbove (n : ℕ) (ρ : T) :
    Realizes (Arrow (RF (n+1)) (fun _=>Arrow (RF n) (fun _=>RF (n+1))))
      (@Fin.succAbove n) finSuccAboveCode ρ := by
  apply Realizes.lam
  rintro p x rfl
  apply Realizes.lam
  rintro i y rfl
  refine ⟨num (p.succAbove i).val,?_,rfl⟩
  let body := T.branch (.app (.app ltCode .arg) (.fst .outer)) (.app succCode .arg) .arg
  have r := lt_eval (Eval.arg (x:=num i.val)
    (f:=T.pair body (.pair (num p.val) (.pair (.lam body) ρ)))) (Eval.left .outer)
  rw [Fin.succAbove]
  split
  · rename_i h
    rw [decide_eq_true (show i.val<p.val from h)] at r
    exact .yes r .arg
  · rename_i h
    rw [decide_eq_false (show ¬i.val<p.val from h)] at r
    exact .no r (succ_eval .arg)

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.fin_induction
