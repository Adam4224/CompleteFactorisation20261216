module

public import BitYCost
public import BitXCompiler

@[expose] public section

/-! Linear decoding of the most-significant-first word. A single pass
accumulates canonical low-bit-first digits. No large power is constructed. -/
namespace BitYCoin
open BitXCode BitYCost KalaiExactCoin

def digits : (k : ℕ) → Word k → T
  | 0,_ => .nil
  | k+1,(b,w) => .pair (.bit b) (digits k w)

theorem repr (k : ℕ) (w : Word k) (x : T) : RWord k w x ↔ x = digits k w := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    obtain ⟨b,t⟩ := w
    constructor
    · rintro ⟨a,c,rfl,rfl,hc⟩
      rw [(ih t c).mp hc]
      rfl
    · rintro rfl
      exact ⟨_,_,rfl,rfl,(ih t _).mpr rfl⟩

theorem dbl {p ρ : T} {i m : ℕ} (h : Within p ρ (num m) i) :
    Within (.app doubleCode p) ρ (num (2*m)) (i+9) := by
  suffices Within (.branch .arg (.literal .nil) (.mk (.literal .nil) .arg))
      (.pair (num m) (.pair (.branch .arg (.literal .nil) (.mk (.literal .nil) .arg)) ρ))
      (num (2*m)) 7 from (Within.app .lam h this).mono (by omega)
  by_cases hz : m = 0
  · subst m
    rw [Nat.mul_zero,num_zero]
    exact (Within.no .arg .literal).mono (by decide)
  rw [num_even m (by omega)]
  exact Within.positive .arg (by omega) (.mk .literal .arg)

theorem digit {p q ρ : T} {i j m : ℕ} {b : Bool}
    (h : Within p ρ (num m) i) (d : Within q ρ (.bit b) j) :
    Within (withDigit p q) ρ (num (2*m+b.toNat)) (i+j+10) := by
  cases b with
  | false => exact (Within.no d (dbl h)).mono (by omega)
  | true =>
    rw [Bool.toNat_true,num_odd]
    exact (Within.yes d (.mk .literal h)).mono (by omega)

def decodeLoop : T :=
  .branch (.fst .arg) (.snd .arg)
    (.app .self (.mk (.snd (.fst .arg)) (withDigit (.snd .arg) (.fst (.fst .arg)))))

def decode : T := .lam (.lam (.app (.lam decodeLoop) (.mk .arg (.literal .nil))))

theorem decode_loop (k : ℕ) (w : Word k) (a : ℕ) (ρ : T) :
    Within decodeLoop (.pair (.pair (digits k w) (num a)) (.pair decodeLoop ρ))
      (num (a*2^k + value k w)) (30*k+7) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero,mul_one,value,Nat.add_zero]
    exact .no Within.arg.left Within.arg.right
  | succ k ih =>
    obtain ⟨b,t⟩ := w
    have step : a*2^(k+1) + value (k+1) (b,t) =
        (2*a+b.toNat)*2^k + value k t := by
      cases b <;> simp only [value,Bool.toNat_true,Bool.toNat_false,pow_succ] <;> ring
    rw [step,digits]
    exact (Within.yes Within.arg.left
      (.app Within.self (.mk Within.arg.left.right
        (digit Within.arg.right Within.arg.left.left)) (ih t (2*a+b.toNat)))).mono (by omega)

theorem decode_count (k : ℕ) (w : Word k) (ρ : T) :
    Within (.app (.lam decodeLoop) (.mk .arg (.literal .nil)))
      (.pair (digits k w) ρ) (num (value k w)) (30*k+13) := by
  have loop := decode_loop k w 0 (.pair (digits k w) ρ)
  rw [zero_mul,zero_add,num_zero] at loop
  exact (Within.app .lam (.mk .arg .literal) loop).mono (by omega)

theorem value_rule (ρ : T) :
    Realizes (Arrow RN (fun k => Arrow (RWord k) (fun _ => RN))) value decode ρ := by
  apply Realizes.lam
  intro k _ _
  apply Realizes.lam
  intro w y h
  rw [(repr k w y).mp h]
  exact ⟨_,(decode_count k w _).value,rfl⟩

end BitYCoin
#print axioms BitYCoin.value_rule
#print axioms BitYCoin.decode_count
