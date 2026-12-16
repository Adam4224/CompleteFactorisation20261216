module

public import BitXCodeFinset
public import Mathlib.Data.Finset.Range

@[expose] public section

/-!
A materialized ascending range. The evaluator uses one downward binary
counter and one accumulator. Each iteration adds the next lower digit
string to the front of the list. The dependent Fin bounds are erased.
-/
namespace BitXCode
set_option autoImplicit false

def rangeBody : T :=
  let prev := T.app predCode (.fst .arg)
  .branch (.fst .arg) (.snd .arg) (.app .self (.mk prev (.mk prev (.snd .arg))))

def rangeCode : T := .lam (.app (.lam rangeBody) (.mk .arg (.literal .nil)))

def nums (xs : List ℕ) := xs.foldr (fun i t => T.pair (num i) t) T.nil

theorem range_eval (ρ : T) (n : ℕ) (xs : List ℕ) :
    Eval rangeBody (.pair (.pair (num n) (nums xs)) (.pair rangeBody ρ))
      (nums (List.range n ++ xs)) := by
  induction n generalizing xs with
  | zero =>
    rw [num_zero,List.range_zero,List.nil_append]
    exact .no (Eval.left .arg) (Eval.right .arg)
  | succ n ih =>
    rw [List.range_succ,List.append_assoc,List.singleton_append]
    have dec {c : T} :
        Eval (.app predCode (.fst .arg)) (.pair (.pair (num (n+1)) (nums xs)) c) (num n) := by
      simpa only [Nat.add_sub_cancel] using
        pred_eval (Eval.left (Eval.arg (x:=.pair (num (n+1)) (nums xs)) (f:=c)))
    exact Eval.positive (Eval.left .arg) (Nat.succ_pos n)
      (.app .self (.mk dec (.mk dec (Eval.right .arg))) (ih (n :: xs)))

theorem nums_realized (xs : List ℕ) : RL RN xs (nums xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact ⟨_,_,rfl,rfl,ih⟩

theorem list_range (ρ : T) :
    Realizes (Arrow RN (fun _ => RL RN)) List.range rangeCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  have ev := range_eval (.pair (num n) (.pair (.app (.lam rangeBody) (.mk .arg (.literal .nil))) ρ)) n []
  rw [List.append_nil] at ev
  exact ⟨_,.app .lam (.mk .arg .literal) ev,nums_realized _⟩

theorem finset_range (ρ : T) :
    Realizes (Arrow RN (fun _ => RFinset RN)) Finset.range rangeCode ρ := by
  obtain ⟨v,ev,r⟩ := list_range ρ
  refine ⟨v,ev,?_⟩
  intro n x hx
  obtain ⟨y,app,rep⟩ := r n x hx
  exact ⟨y,app,List.range n,rfl,rep⟩

theorem finRange_values (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem rep_finRange (n : ℕ) {v : T} (rep : RL RN (List.range n) v) :
    RL (RF n) (List.finRange n) v := by
  rw [← finRange_values] at rep
  generalize List.finRange n = xs at rep ⊢
  induction xs generalizing v with
  | nil => exact rep
  | cons i xs ih =>
    obtain ⟨a,b,rfl,hi,hs⟩ := rep
    exact ⟨a,b,rfl,hi,ih hs⟩

theorem list_finRange (ρ : T) :
    Realizes (Arrow RN (fun n => RL (RF n))) List.finRange rangeCode ρ := by
  obtain ⟨v,ev,r⟩ := list_range ρ
  refine ⟨v,ev,?_⟩
  intro n x hx
  obtain ⟨y,app,rep⟩ := r n x hx
  exact ⟨y,app,rep_finRange n rep⟩

theorem fin_fintype (ρ : T) :
    Realizes (Arrow RN (fun n => RFintype (RF n))) Fin.fintype rangeCode ρ := by
  obtain ⟨v,ev,r⟩ := list_finRange ρ
  refine ⟨v,ev,?_⟩
  intro n x hx
  obtain ⟨y,app,rep⟩ := r n x hx
  exact ⟨y,app,List.finRange n,rfl,rep⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.fin_fintype
