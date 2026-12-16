module

public import BitYArithmeticJacobi
public import NativeEulerJacobi

@[expose] public section

/-! An Euler–Jacobi base test. The natural base is already reduced
and the odd modulus is greater than one. Compare canonical residues,
including the negative Jacobi symbol via the residue n−1. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree NativeEulerJacobi

theorem base_spec (a n : ℕ) (big : 1 < n) :
    atBase n a = (decide (Nat.gcd a n = 1) &&
      decide (Nat.powMod a (n/2) n = (jacobiSym (a:ℤ) n : ZMod n).val)) := by
  let _ : NeZero n := ⟨by omega⟩
  apply Bool.eq_iff_iff.mpr
  rw [atBase_iff, Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    Nat.coprime_iff_gcd_eq_one,←(ZMod.val_injective n).eq_iff,←Nat.cast_pow,
    ZMod.val_natCast,Nat.powMod_def]

def symbolResidue : T :=
  .branch (.fst .arg) (.snd .arg) (.app predCode (.snd (.fst .outer)))

theorem symbol_counted (ρ : T) (a n : ℕ) (big : 1 < n) :
    Within symbolResidue (.pair (integer (jacobiSym (a:ℤ) n))
      (.pair symbolResidue (.pair (.pair (num a) (num n)) ρ)))
      (num (jacobiSym (a:ℤ) n : ZMod n).val) (15*n.size+15) := by
  rcases jacobiSym.trichotomy (a:ℤ) n with h|h|h
  · rw [h,Int.cast_zero,ZMod.val_zero]
    exact ⟨_,by omega,.no (.fst (.fst .env)) (.snd (.fst .env))⟩
  · rw [h,Int.cast_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt big]
    exact ⟨_,by omega,.no (.fst (.fst .env)) (.snd (.fst .env))⟩
  · have eq : (-1 : ZMod n).val = n-1 := by
      cases n with
      | zero => omega
      | succ n => exact ZMod.val_neg_one n
    rw [h,Int.cast_neg,Int.cast_one,eq]
    have e : Counted (.snd (.fst .outer)) (.pair (integer (-1))
        (.pair symbolResidue (.pair (.pair (num a) (num n)) ρ))) (num n) 5 :=
      .snd (.fst (.snd (.snd .env)))
    obtain ⟨c,hc,ec⟩ := pred_counted e
    exact ⟨_,by omega,.yes (.fst (.fst .env)) ec⟩

def baseCode : T :=
  let a := T.fst .arg
  let n := T.snd .arg
  let g := T.app (.app gcdCode a) n
  let e := T.app (.app (.app powModCode a) (.snd n)) n
  let s := T.app (.lam symbolResidue) (.app (.lam Jacobi.loop) .arg)
  .branch (.app (.app eqCode g) (.literal (num 1))) (.literal (.bit false))
    (.app (.app eqCode e) s)

def basePrice (w : ℕ) := (w+w+1)*gcdStepCost w + w*powModStep w +
  (w+w)*jacobiStep w + 91*w + 935

theorem base_counted (ρ : T) (a n : ℕ) (lt : a < n) (ho : n%2=1) (big : 1 < n) :
    Within baseCode (.pair (.pair (num a) (num n)) ρ) (.bit (atBase n a))
      (basePrice n.size) := by
  let frame := T.pair (.pair (num a) (num n)) ρ
  have x : Counted (.fst .arg) frame (num a) 3 := .fst (.fst .env)
  have y : Counted (.snd .arg) frame (num n) 3 := .snd (.fst .env)
  have aw := Nat.size_le_size lt.le
  obtain ⟨i,hi,eg⟩ := gcd_counted x y
  obtain ⟨j,hj,ej⟩ := eq_counted eg (Counted.literal (v := num 1))
  rw [Nat.size_one] at hj
  unfold gcdCost at hi
  rw [max_eq_right aw] at hi
  have gs := Nat.mul_le_mul_right (gcdStepCost n.size)
    (by omega : a.size+n.size+1 ≤ n.size+n.size+1)
  rw [base_spec a n big]
  unfold basePrice
  by_cases cop : Nat.gcd a n = 1
  · rw [decide_eq_true cop] at ej ⊢
    rw [Bool.true_and]
    obtain ⟨k,hk,ek⟩ := powMod_counted x (half y) y (by omega)
    unfold powModCost at hk
    rw [max_eq_right aw] at hk
    have pow := Nat.mul_le_mul_right (powModStep n.size) (Nat.size_le_size (Nat.div_le_self n 2))
    obtain ⟨l,hl,el⟩ := jacobi_loop frame a n n.size lt ho big le_rfl
    have jac := Nat.mul_le_mul_right (jacobiStep n.size)
      (by omega : a.size+n.size ≤ n.size+n.size)
    obtain ⟨r,hr,er⟩ := symbol_counted ρ a n big
    have sym := Counted.app (Counted.lam (ρ:=frame))
      (Counted.app .lam (Counted.fst .env) el) er
    obtain ⟨s,hs,es⟩ := eq_counted ek sym
    have width : (Nat.powMod a (n/2) n).size ≤ n.size := by
      rw [Nat.powMod_def]
      exact Nat.size_le_size (Nat.mod_lt _ (by omega : 0<n)).le
    exact ⟨_,by omega,.yes ej es⟩
  · rw [decide_eq_false cop] at ej ⊢
    exact ⟨_,by omega,.no ej .literal⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.base_counted
