module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

/-! Astra 6.2. The deterministic bounded Euler--Jacobi scan evaluates
integer Jacobi symbols and binary powers in the finite residue ring. -/
namespace NativeEulerJacobi

/-- This computes in a finite residue ring at every multiplication. -/
def binaryPower {n : ℕ} (a : ZMod n) : ℕ → ZMod n :=
  Nat.binaryRec 1 (fun bit _ y => if bit then y*y*a else y*y)

theorem binary_power {n : ℕ} (a : ZMod n) (e : ℕ) :
    binaryPower a e = a^e := by
  induction e using Nat.binaryRec with
  | zero => simp [binaryPower]
  | bit bit e ih =>
    rw [binaryPower, Nat.binaryRec_eq bit e (Or.inl (by simp))]
    change (if bit then binaryPower a e * binaryPower a e * a
      else binaryPower a e * binaryPower a e) = a ^ Nat.bit bit e
    rw [ih]
    cases bit <;> simp [Nat.bit_val, two_mul, pow_add]

/-- The base is a positive integer less than the candidate in the scan. -/
def atBase (n a : ℕ) : Bool :=
  decide (a.Coprime n) &&
    decide (binaryPower (a : ZMod n) (n/2) = (jacobiSym (a : ℤ) n : ZMod n))

theorem atBase_iff (n a : ℕ) :
    atBase n a = true ↔ a.Coprime n ∧
      (a : ZMod n)^(n/2) = (jacobiSym (a : ℤ) n : ZMod n) := by
  simp [atBase,binary_power]

theorem prime_base {n a : ℕ} (p : n.Prime) (ap : 0<a) (lt : a<n) :
    atBase n a = true := by
  letI : Fact n.Prime := ⟨p⟩
  apply (atBase_iff n a).mpr
  refine ⟨((p.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ap lt)).symm,?_⟩
  rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow,Int.cast_natCast]

/-- There are at most k calls to the base test, even on composite inputs. -/
def scan (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => atBase n (k+1) && scan n k

theorem scan_iff (n k : ℕ) :
    scan n k = true ↔ ∀ a,0<a → a≤k → atBase n a=true := by
  induction k with
  | zero => simp [scan]; omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true,ih]
    constructor
    · intro ⟨last,prev⟩ a ap ak
      by_cases eq : a=k+1
      · exact eq ▸ last
      · exact prev a ap (by omega)
    · intro h
      exact ⟨h (k+1) (by omega) (by omega),fun a ap ak => h a ap (by omega)⟩

def bound (C n : ℕ) : ℕ := min (n-1) (C*(n.size+1)^5)

def test (C n : ℕ) : Bool :=
  if n=2 then true else
  if n<2 ∨ Even n then false else scan n (bound C n)

theorem bound_lt (C : ℕ) {n : ℕ} (pos : 0<n) : bound C n<n :=
  (min_le_left _ _).trans_lt (by omega)

theorem prime_passes (C : ℕ) {n : ℕ} (p : n.Prime) : test C n=true := by
  by_cases two : n=2
  · simp [test,two]
  have twole := p.two_le
  have odd := p.odd_of_ne_two two
  have notEven := Nat.not_even_iff_odd.mpr odd
  simp only [test,if_neg two,not_lt.mpr twole,notEven,or_self,if_false]
  apply (scan_iff _ _).mpr
  exact fun _ ap ak => prime_base p ap (ak.trans_lt (bound_lt C p.pos))

/-- A witness is needed only for the odd composite inputs. -/
def HasWitnessBound (C : ℕ) : Prop :=
  ∀ n,2<n → Odd n → ¬n.Prime →
    ∃ a,0<a ∧ a≤bound C n ∧ atBase n a=false

theorem exact_of_witness {C : ℕ} (W : HasWitnessBound C) :
    ∀ n,test C n=true ↔ n.Prime := by
  intro n
  refine ⟨?_,prime_passes C⟩
  intro h
  by_contra np
  have two : n≠2 := fun e => np (e ▸ Nat.prime_two)
  have neither : ¬(n<2 ∨ Even n) := by
    intro contra
    rw [test,if_neg two,if_pos contra] at h
    cases h
  have ge := not_lt.mp (fun m => neither (Or.inl m))
  have odd := Nat.not_even_iff_odd.mp (fun e => neither (Or.inr e))
  obtain ⟨a,ap,ak,bad⟩ := W n (lt_of_le_of_ne ge two.symm) odd np
  have hscan : scan n (bound C n) = true := by
    simpa only [test,if_neg two,if_neg neither] using h
  have accepted := (scan_iff _ _).mp hscan a ap ak
  simp [bad] at accepted

end NativeEulerJacobi
