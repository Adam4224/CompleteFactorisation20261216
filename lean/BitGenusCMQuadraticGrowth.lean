module

public import BitGenusCMFourfold
public import BitGenusCMRankPadding

@[expose] public section

/-! The homogeneous coordinate ring has at most quadratic growth in the degree. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)


open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

include T

theorem grade_form {P : Vec M O → κ O} (h : Form n P) :
    L.Grade O (4*n) (fun x => P (N.coord x)) := by
  induction h with
  | zero k => exact Grade.zero L O ((by decide : Even 4).mul_right k)
  | const a =>
    have h := ((N.coord_grade T 0).pow 0).smul a
    simpa only [pow_zero,Pi.one_def,Pi.smul_def,smul_eq_mul,mul_one] using h
  | add _ _ u v =>
    have h := u.sub (v.smul (-1))
    simpa only [neg_one_smul,sub_neg_eq_add,Pi.add_def] using h
  | step i _ g =>
    rw [Nat.mul_succ]
    exact g.mul (N.coord_grade T i)

theorem upper (pos : 0 < n) (r : Model.Rank N.coord n m) : m ≤ 256*n^2 := by
  have h : ∃ k : ℕ, n ≤ (2^k)^2 := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt n (show 1 < (2:ℕ) by decide)
    exact ⟨k,by nlinarith [show 0 < (2:ℕ)^k by positivity]⟩
  let k := Nat.find h
  have lo : n ≤ (2^k)^2 := Nat.find_spec h
  have hi : (2^k)^2 ≤ 4*n := by
    by_cases e : k = 0
    · rw [e]; simp; omega
    have t : ¬ n ≤ (2^(k-1))^2 := Nat.find_min h (show k-1 < k by omega)
    have a : (2:ℕ)^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [a,mul_pow]
    omega
  obtain ⟨Z,inst,H,card,g,li⟩ := Model.Rank.increase T.model T.domain r lo
  have gr (i) : L.Grade O ((2*2^k)^2) (H i) := by
    obtain ⟨P,u,v⟩ := g i
    rw [funext v,mul_pow]
    exact T.grade_form u
  let : NeZero (2*2^k) := ⟨by positivity⟩
  have e : O.valuation ((2*2^k:ℕ) : ℂ) = 1 := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,T.two,one_pow,one_mul]
  have a := grade_bound T (even_two.mul_right _) e gr li
  rw [card,show (2*2^k)^4 = 16*((2^k)^2)^2 by ring] at a
  exact a.trans (by nlinarith [Nat.pow_le_pow_left hi 2])
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.upper
