module

public import BitYPreWalk

@[expose] public section

/-! The preliminary answer only uses the first prime in the extracted
record. Its exponent and the complementary cofactor do not affect that
choice. -/
namespace BitYPre

open SmallFactorDispatcher (Outcome divideFacts joined powered leaf)
open SmallFactorStreamedTrials (Input ret thenRead transform)
open BitScreenArithmeticGenusPrefix (Trial node run)

def firstTreePrime (y : ℕ) : {a : ℕ} → SmallPart.Tree a → Option ℕ
  | _,.one => none
  | _,.prime p _ => if p≤y then some p else none
  | _,.exhausted _ _ => none
  | _,.split _ _ l r => (firstTreePrime y l).or (firstTreePrime y r)
  | _,.power d _ => firstTreePrime y d

theorem first_tree_eq (y : ℕ) {a : ℕ} (t : SmallPart.Tree a) :
    (List.head? (SmallPart.extract y t).1).map Prod.fst = firstTreePrime y t := by
  induction t with
  | one => rfl
  | prime p hp => by_cases h : p≤y <;> simp only [SmallPart.extract,firstTreePrime,h,ite_true,ite_false,List.head?_nil,
      List.head?_cons,Option.map_none,Option.map_some]
  | exhausted => rfl
  | split ha hb l r hl hr =>
    simp only [SmallPart.extract,firstTreePrime,List.head?_append,← hl,← hr]
    cases (SmallPart.extract y l).1 <;> rfl
  | power l k ih =>
    rw [firstTreePrime,← ih]
    cases fs : (SmallPart.extract y l).1 with
    | nil => simp [SmallPart.extract,SmallPart.raise,fs]
    | cons p ps => simp [SmallPart.extract,SmallPart.raise,fs]

theorem first_tree_cast (y : ℕ) {a b : ℕ} (h : a=b) (t : SmallPart.Tree a) :
    firstTreePrime y (h ▸ t) = firstTreePrime y t := by subst b; rfl

def firstRun (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial) (y L : ℕ) :
    ℕ → (a : ℕ) → 0<a → Input (Option ℕ)
  | 0,a,pos => ret (firstTreePrime y (leaf a pos))
  | h+1,a,pos => if a=1 then ret none else thenRead (node rh grh tn a y L pos) fun
    | .one _ => ret none
    | .prime _ => ret (if a≤y then some a else none)
    | .exhausted _ => ret none
    | .divide d =>
      thenRead (firstRun rh grh tn y L h d.val (by have := d.property.1; omega)) fun l =>
        transform (firstRun rh grh tn y L h (a/d.val) (by have := (divideFacts d).1; omega)) (Option.or l)
    | .compress p => firstRun rh grh tn y L h p.base (by have := p.base_ge; omega)

theorem firstRun_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial)
    (y L h a : ℕ) (pos : 0<a) :
    firstRun rh grh tn y L h a pos = transform (run rh grh tn y L h a pos) (firstTreePrime y) := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    funext w
    rw [firstRun,run]
    by_cases one : a=1
    · subst a
      rfl
    · rw [ite_eq_right one,dite_eq_right one]
      unfold transform thenRead
      cases out : node rh grh tn a y L pos w with
      | none => rfl
      | some reply =>
        obtain ⟨o,rest⟩ := reply
        cases o with
        | one eq => cases eq; rfl
        | prime hp => rfl
        | exhausted hp => rfl
        | divide d =>
          dsimp only
          simp only [ih]
          simp only [SmallFactorStreamedWalk.afterInput,transform,thenRead]
          cases leftEq : run rh grh tn y L h d.val _ rest with
          | none => rfl
          | some leftOut =>
            obtain ⟨x,s⟩ := leftOut
            have rp : 0<a/d.val := by have := (divideFacts d).1; omega
            dsimp only [ret]
            cases rightEq : run rh grh tn y L h (a/d.val) rp s with
            | none => rfl
            | some rightOut =>
              obtain ⟨u,t⟩ := rightOut
              unfold joined
              simp only [first_tree_cast,firstTreePrime]
        | compress p =>
          dsimp only
          simp only [ih]
          simp only [SmallFactorStreamedWalk.afterInput,transform,thenRead]
          cases childEq : run rh grh tn y L h p.base _ rest with
          | none => rfl
          | some childOut =>
            obtain ⟨u,t⟩ := childOut
            unfold powered
            simp only [first_tree_cast,firstTreePrime,ret]

end BitYPre
