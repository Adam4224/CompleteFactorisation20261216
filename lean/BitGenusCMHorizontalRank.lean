module

public import BitGenusCMDeckRank

@[expose] public section

/-! Horizontal sections in a fixed sign sector have rank at most one for the primes of the theorem. -/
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


theorem comparison_square (p : ℕ) (large : 8100 ≤ p) :
    ∃ r : ℕ, 0 < r ∧ r < p ∧ Even r ∧ 32^2*p + 64*p ≤ r^2 ∧ r^4 < 32^4*2*p^2 := by
  let s := Nat.sqrt p
  have hs : 90 ≤ s := Nat.le_sqrt.mpr large
  have lo : p < (s+1)*(s+1) := Nat.lt_succ_sqrt p
  have hi : s*s ≤ p := Nat.sqrt_le p
  let r := 34*(s+1)
  have u : r^2 < 1300*p := by
    unfold r
    nlinarith [Nat.mul_le_mul_left s hs]
  refine ⟨r,by unfold r; positivity,?_,?_,?_,?_⟩
  · nlinarith
  · exact (by decide : Even 34).mul_right _
  · unfold r; nlinarith
  · nlinarith [Nat.mul_le_mul_left (r^2) u.le,Nat.mul_le_mul_left (1300*p) u.le]

variable {p : ℕ} [Fact p.Prime] [CharP (κ O) p] {c : M → ℂ}

omit [Fact p.Prime] in
theorem unit_lt (hk : 0 < k) (e : k < p) : O.valuation k = 1 := by
  have a := val_nat O k
  apply le_antisymm a
  rw [← not_lt,← red_eq_zero a,red_nat,CharP.cast_eq_zero_iff _ p]
  exact Nat.not_dvd_of_pos_of_lt hk e

theorem horizontal_rank (T : N.Frame) (hp : O.valuation p < 1) (large : 8100 ≤ p)
    {H : Bool → V → ℂ} (h : ∀ i, Sector N p c (H i)) :
    ¬ LinearIndependent (κ O) (fun i => L.image O (H i)) := by
  intro li
  obtain ⟨r,pos,lt,ev,lo,hi⟩ := comparison_square p large
  let := NeZero.mk pos.ne'
  have a := packet_rank T hp (by decide : Even 32) (unit_lt (by decide) (by omega : 32 < p))
    h li ev (unit_lt pos lt) lo
  rw [Fintype.card_bool] at a
  exact hi.not_ge a

theorem sector_proportional (T : N.Frame) (hp : O.valuation p < 1) (large : 8100 ≤ p)
    (h : Sector N p c F) (g : Sector N p c G) (nf : L.image O F ≠ 0) (ng : L.image O G ≠ 0) :
    ∃ a : κ O, a ≠ 0 ∧ L.image O F = a • L.image O G := by
  let H (i : Bool) := if i then G else F
  have dep := horizontal_rank T hp large (H := H) (c := c) (by
    intro i; cases i; exact h; exact g)
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨d,eq,i,ne⟩ := dep
  simp only [Fintype.sum_bool,H,ite_true,Bool.false_eq_true,ite_false] at eq
  have a : d false ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at eq
    have b := (smul_eq_zero.mp eq).resolve_right ng
    cases i <;> contradiction
  have b : d true ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at eq
    exact (smul_ne_zero a nf) eq
  refine ⟨(d false)⁻¹ * -d true,mul_ne_zero (inv_ne_zero a) (neg_ne_zero.mpr b),?_⟩
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq),inv_smul_smul₀ a]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.sector_proportional
