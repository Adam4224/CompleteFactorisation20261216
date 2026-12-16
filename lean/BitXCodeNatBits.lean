module

public import BitXCodeNatSize
public import BitXCodeNatSub
import all BitXCodeNat

@[expose] public section

/-! Digit operations for the arithmetic compiler. Right shift terminates
on an empty input even when the shift count is very large. -/
namespace BitXCode
open private half_size from BitXCodeNat
set_option autoImplicit false
set_option maxRecDepth 6000

theorem log2_half (n : ℕ) : n.log2 = (n/2).size := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split
    · rw [ih (n/2) (by omega),←half_size (by omega : 0<n/2)]
    · rw [show n/2=0 by omega,Nat.size_zero]

def log2Code : T := .lam (.app sizeCode (.snd .arg))

theorem nat_log2 (ρ : T) : Realizes (Arrow RN (fun _ => RN)) Nat.log2 log2Code ρ := by
  apply Realizes.lam
  rintro n x rfl
  refine ⟨_,size_eval (Eval.half .arg),?_⟩
  change num (n/2).size = num n.log2
  rw [log2_half]

def shiftRightBody : T :=
  .branch (.fst .arg) (.literal .nil)
    (.branch (.snd .arg) (.fst .arg)
      (.app .self (.mk (.snd (.fst .arg)) (.app predCode (.snd .arg)))))

def shiftLeftBody : T :=
  .branch (.fst .arg) (.literal .nil)
    (.branch (.snd .arg) (.fst .arg)
      (.app .self (.mk (.app doubleCode (.fst .arg)) (.app predCode (.snd .arg)))))

def shiftRightCode := binary shiftRightBody
def shiftLeftCode := binary shiftLeftBody

theorem shiftRight_body (ρ : T) (m n : ℕ) :
    Eval shiftRightBody (Frame shiftRightBody ρ m n) (num (m >>> n)) := by
  induction n generalizing m with
  | zero =>
    by_cases hm : m=0
    · subst m
      rw [Nat.zero_shiftRight,num_zero]
      exact .no (Eval.zero .first) .literal
    exact Eval.positive .first (by omega) (.no (Eval.zero .second) .first)
  | succ n ih =>
    by_cases hm : m=0
    · subst m
      rw [Nat.zero_shiftRight,num_zero]
      exact .no (Eval.zero .first) .literal
    rw [Nat.shiftRight_succ_inside]
    exact Eval.positive .first (by omega) (Eval.positive .second (Nat.succ_pos n)
      (.app .self (.mk (Eval.half .first) (pred_eval .second)) (ih _)))

theorem shiftLeft_body (ρ : T) (m n : ℕ) :
    Eval shiftLeftBody (Frame shiftLeftBody ρ m n) (num (m <<< n)) := by
  induction n generalizing m with
  | zero =>
    by_cases hm : m=0
    · subst m
      rw [Nat.zero_shiftLeft,num_zero]
      exact .no (Eval.zero .first) .literal
    exact Eval.positive .first (by omega) (.no (Eval.zero .second) .first)
  | succ n ih =>
    by_cases hm : m=0
    · subst m
      rw [Nat.zero_shiftLeft,num_zero]
      exact .no (Eval.zero .first) .literal
    rw [Nat.shiftLeft_succ_inside]
    exact Eval.positive .first (by omega) (Eval.positive .second (Nat.succ_pos n)
      (.app .self (.mk (double_eval .first) (pred_eval .second)) (ih _)))

theorem nat_shiftRight (ρ : T) : Realizes RN₂ Nat.shiftRight shiftRightCode ρ :=
  binary_nat shiftRight_body ρ

theorem nat_shiftLeft (ρ : T) : Realizes RN₂ Nat.shiftLeft shiftLeftCode ρ :=
  binary_nat shiftLeft_body ρ

def landBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let digit := T.branch (.fst x) (.literal .nil) (.fst y)
  .branch x (.literal .nil) (.branch y (.literal .nil)
    (withDigit (.app .self (.mk (.snd x) (.snd y))) digit))

def landCode := binary landBody

theorem land_body (ρ : T) (m n : ℕ) :
    Eval landBody (Frame landBody ρ m n) (num (m &&& n)) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    by_cases hm : m=0
    · subst m
      rw [Nat.zero_and,num_zero]
      exact .no (Eval.zero .first) .literal
    refine Eval.positive .first (by omega) ?_
    by_cases hn : n=0
    · subst n
      rw [Nat.and_zero,num_zero]
      exact .no (Eval.zero .second) .literal
    refine Eval.positive .second (by omega) ?_
    have half : Eval (.app .self (.mk (.snd (.fst .arg)) (.snd (.snd .arg))))
        (Frame landBody ρ m n) (num (m/2 &&& n/2)) :=
      .app .self (.mk (Eval.half .first) (Eval.half .second)) (ih (m/2) (by omega) (n/2))
    have digit : Eval (.branch (.fst (.fst .arg)) (.literal .nil) (.fst (.snd .arg)))
        (Frame landBody ρ m n) (.bit (decide ((m &&& n)%2=1))) := by
      rw [show decide ((m &&& n)%2=1)=decide (m%2=1 ∧ n%2=1) from
        decide_eq_decide.mpr Nat.and_mod_two_eq_one]
      by_cases b : m%2=1
      · simp only [b,true_and]
        exact .yes (Eval.odd .first b) (Eval.low .second)
      · simp only [b,false_and,decide_false]
        exact .no (Eval.even .first b) .literal
    have eq : 2*(m/2 &&& n/2)+(decide ((m &&& n)%2=1)).toNat = m &&& n := by
      rw [←Nat.and_div_two]
      by_cases h : (m &&& n)%2=1
      · rw [decide_eq_true h,Bool.toNat_true]; omega
      · rw [decide_eq_false h,Bool.toNat_false]; omega
    exact eq ▸ withDigit_eval half digit

theorem nat_land (ρ : T) : Realizes RN₂ Nat.land landCode ρ := binary_nat land_body ρ

theorem nat_ble (ρ : T) : Realizes (Arrow RN (fun _ => Arrow RN (fun _ => RB))) Nat.ble leCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  refine ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (le_body _ m n),?_⟩
  change T.bit (decide (m≤n)) = T.bit (Nat.ble m n)
  rfl

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_log2
set_option linter.hashCommand false in
#print axioms BitXCode.nat_land
