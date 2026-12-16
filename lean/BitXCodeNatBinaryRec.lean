module

public import BitXCodeNatOps

@[expose] public section

/-! Binary recursion follows the actual links of a canonical digit string.
The motive may depend on the represented value at every suffix. -/
namespace BitXCode
set_option autoImplicit false
universe u

def binaryRecBody : T :=
  let initial := T.fst (.snd (.snd .outer))
  let step := T.fst .outer
  .branch .arg initial
    (.app (.app (.app step (.fst .arg)) (.snd .arg)) (.app .self (.snd .arg)))

def binaryRecCode : T := .lam (.lam (.lam binaryRecBody))

theorem num_bit {b : Bool} {n : ℕ} (proper : n=0→b=true) :
    num (Nat.bit b n) = .pair (.bit b) (num n) := by
  cases b with
  | false =>
    have pos : 0<n := Nat.pos_of_ne_zero (fun h=>Bool.false_ne_true (proper h))
    exact num_even _ pos
  | true => exact num_odd _

theorem nat_binaryRec {motive : ℕ → Sort u} (R : ∀ i, Rel (motive i)) (ρ : T) :
    Realizes (Arrow (R 0) (fun _ =>
      Arrow (Arrow RB (fun b => Arrow RN (fun i =>
        Arrow (R i) (fun _ => R (Nat.bit b i))))) (fun _ => Arrow RN R)))
      (@Nat.binaryRec motive) binaryRecCode ρ := by
  apply Realizes.lam
  intro init x hx
  apply Realizes.lam
  intro step y hy
  apply Realizes.lam
  rintro n z rfl
  induction n using Nat.binaryRec' with
  | zero =>
    refine ⟨x,?_,hx⟩
    rw [num_zero]
    exact .no .arg (Eval.left (Eval.right (Eval.right .outer)))
  | bit b n proper ih =>
    obtain ⟨prev,eval,hprev⟩ := ih
    obtain ⟨f,applyBit,hf⟩ := hy b (.bit b) rfl
    obtain ⟨g,applyStep,hg⟩ := hf n (num n) rfl
    obtain ⟨v,applyPrev,hv⟩ := hg (Nat.binaryRec (motive:=motive) init step n) prev hprev
    rw [Nat.binaryRec_eq b n (.inr proper),num_bit proper]
    exact ⟨v,.yes .arg (applyPrev.run
      (applyStep.run (applyBit.run (Eval.left .outer) (Eval.left .arg)) (Eval.right .arg))
      (.app .self (Eval.right .arg) eval)),hv⟩

def bitCode : T := .lam (.lam (withDigit .arg (.fst .outer)))

theorem nat_bit (ρ : T) :
    Realizes (Arrow RB (fun _=>Arrow RN (fun _=>RN))) Nat.bit bitCode ρ := by
  apply Realizes.lam
  rintro b x rfl
  apply Realizes.lam
  rintro n y rfl
  refine ⟨_,withDigit_eval .arg (Eval.left .outer),?_⟩
  change num (2*n+b.toNat)=num (Nat.bit b n)
  rw [Nat.bit_val]

theorem nat_div2 (ρ : T) : Realizes (Arrow RN (fun _=>RN)) Nat.div2 (.lam (.snd .arg)) ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,Eval.half .arg,rfl⟩

theorem nat_bodd (ρ : T) : Realizes (Arrow RN (fun _=>RB)) Nat.bodd (.lam (.fst .arg)) ρ := by
  apply Realizes.lam
  rintro n x rfl
  refine ⟨_,Eval.low .arg,?_⟩
  change T.bit (decide (n%2=1))=T.bit (Nat.testBit n 0)
  rw [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one]

def testBitBody : T := .fst (.app (.lam shiftRightBody) .arg)
def testBitCode := binary testBitBody

theorem testBit_body (ρ : T) (m n : ℕ) :
    Eval testBitBody (Frame testBitBody ρ m n) (.bit (m.testBit n)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,←Nat.shiftRight_eq_div_pow]
  exact Eval.low (.app .lam .arg (shiftRight_body _ m n))

theorem nat_testBit (ρ : T) :
    Realizes (Arrow RN (fun _=>Arrow RN (fun _=>RB))) Nat.testBit testBitCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (testBit_body _ m n),rfl⟩

def dvdBody : T := .app zeroCode (.app (.app modCode (.snd .arg)) (.fst .arg))
def dvdCode := binary dvdBody

theorem dvd_body (ρ : T) (m n : ℕ) :
    Eval dvdBody (Frame dvdBody ρ m n) (.bit (decide (m∣n))) := by
  rw [show decide (m∣n)=decide (n%m=0) from decide_eq_decide.mpr Nat.dvd_iff_mod_eq_zero]
  exact zero_eval (mod_eval .second .first)

theorem nat_decidable_dvd (ρ : T) :
    Realizes (Arrow RN (fun m => Arrow RN (fun n => RD (m∣n)))) Nat.decidable_dvd dvdCode ρ :=
  binary_dec (· ∣ ·) Nat.decidable_dvd dvd_body ρ

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_binaryRec
set_option linter.hashCommand false in
#print axioms BitXCode.nat_decidable_dvd
