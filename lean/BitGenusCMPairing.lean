module

public import BitGenusCMSpecialization

@[expose] public section

/-! Tensor form of Riemann's identity. The pair kernel is symmetric
and its sixteen translated kernels resolve the flip of two variables. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

def K (x y : V) := N.value (x+y) * N.value (x-y)

theorem K_comm (x y : V) : N.K x y = N.K y x := by
  rw [K,K,add_comm,← neg_sub x y,N.value_neg]

theorem K_neg (x y : V) : N.K (-x) y = N.K x y := by
  rw [K,K,show -x+y = -(x-y) by abel,show -x-y = -(x+y) by abel,
    N.value_neg,N.value_neg,mul_comm]

theorem K_zero (x : V) : N.K x 0 = N.value x ^ 2 := by simp [K,sq]

def B (t : Characteristic) (x y : V) :=
  red O (phase (L.ι (L.rep t)) x) * N.K (x - half (L.ι (L.rep t))) y

def block (u v x y : V) : Four := ![u+x,u-x,v+y,v-y]

theorem block_s (u v x y : V) : s (block u v x y) = u+v := by
  rw [s,Fin.sum_univ_four]
  change half (u+x+(u-x)+(v+y)+(v-y)) = _
  rw [show u+x+(u-x)+(v+y)+(v-y) = (u+v)+(u+v) by abel,half_twice]

theorem block_r (u v x y t : V) :
    r (block u v x y) t = block (-(v-half t)) (-(u-half t)) x y := by
  funext i
  rw [r,block_s]
  fin_cases i <;> simp [block] <;> abel

theorem block_pair (u v x y : V) :
    ∏ i, N.value (block u v x y i) = N.K u x * N.K v y := by
  rw [Fin.prod_univ_four,K,K,← mul_assoc]
  rfl

abbrev Q (L : Periods M) := ↥L.rational

def pair (x y : Q L) := N.K x.val y.val
def shifted (t : Characteristic) (x y : Q L) := N.B t x.val y.val

theorem swap (h₂ : O.valuation 2 = 1) :
    ∃ c : κ O, c ≠ 0 ∧ ∀ u v x y : Q L,
      ∑ t, N.shifted t u y * N.shifted t v x = c * (N.pair u x * N.pair y v) := by
  obtain ⟨c,hc,add⟩ := N.riemann h₂
  have hn : (2:κ O) ≠ 0 := (val_two_iff O).mp h₂
  have h16 : (16:κ O) ≠ 0 := by rw [show (16:κ O) = 2^4 by ring]; exact pow_ne_zero _ hn
  refine ⟨c,fun h => h16 (by rw [← hc,h,zero_pow (by decide)]),fun u v x y => ?_⟩
  have h := add (block u.val v.val x.val y.val) (by
    intro i
    fin_cases i
    · exact L.rational.add_mem u.property x.property
    · exact L.rational.sub_mem u.property x.property
    · exact L.rational.add_mem v.property y.property
    · exact L.rational.sub_mem v.property y.property)
  rw [block_pair,K_comm N v.val y.val] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro t _
  rw [block_s,block_r,block_pair,K_neg,K_neg,phase_add',
    red_mul (val_phase O (L.rational_period _) u.property).le
      (val_phase O (L.rational_period _) v.property).le]
  unfold shifted B
  ring

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.swap
