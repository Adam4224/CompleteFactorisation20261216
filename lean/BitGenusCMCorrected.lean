module

public import BitGenusCMAxes

@[expose] public section

/-! Correct the covariant derivative by the additive term from translated pairs. -/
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

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)


def δ (n : ℕ) (F : V → ℂ) (v x : V) := D n F v x - n * N.G v x * F x

variable {N} {x y v : V} {μ : O.ValueGroup} {m n k : ℕ} {F H : V → ℂ}

theorem δ_mul (h : Degree n F) (g : Degree m H) (N : L.Normalized O) (v x : V) :
    N.δ (n+m) (fun t => F t * H t) v x =
      N.δ n F v x * H x + F x * N.δ m H v x := by
  rw [δ,h.D_mul g,δ,δ,Nat.cast_add]
  ring

theorem δ_pow (h : Degree n F) (N : L.Normalized O) (m : ℕ) (v x : V) :
    N.δ (n*m) (fun t => F t ^ m) v x =
      m * F x ^ (m-1) * N.δ n F v x := by
  rw [δ,h.D_pow,δ,Nat.cast_mul]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one,pow_succ]; ring

theorem val_mul {a b : ℂ} (ha : O.valuation a ≤ μ) (hb : O.valuation b ≤ 1) :
    O.valuation (a*b) ≤ μ := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left hb zero_le).trans (by rw [mul_one]; exact ha)

theorem val_mul' {a b : ℂ} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ μ) :
    O.valuation (a*b) ≤ μ := by rw [mul_comm]; exact val_mul hb ha

variable (h : N.Tests v μ) (T : N.Frame)
include h T

theorem Tests.shifted (hx : x ∈ L.rational) (hy : y ∈ L.rational)
    (uy : O.valuation (N.G v y) ≤ μ) :
    O.valuation (N.δ 1 (shift 1 y N.f.unitary) v x) ≤ μ := by
  have r := O.valuation.map_sub_le uy (h.G_add T hx hy)
  rw [show N.G v y - (N.G v x + N.G v y - N.G v (x+y)) =
    N.G v (x+y) - N.G v x by ring] at r
  have s := L.rational.add_mem hx hy
  rw [δ,(degree_one N.f).D_translate,shift,pow_one,Nat.cast_one,one_mul,
    show phase y (-x) * D 1 N.f.unitary v (x+y) - N.G v x * (phase y (-x) * N.f.unitary (x+y)) =
      phase y (-x) * ((N.d v (x+y) - N.G v (x+y) * N.f.unitary (x+y)) +
      (N.G v (x+y) - N.G v x) * N.f.unitary (x+y)) by unfold d; ring,
    map_mul,val_phase O hy (L.rational.neg_mem hx),one_mul]
  exact O.valuation.map_add_le (h.error T s) (val_mul r (N.integral T.two s))

theorem Tests.rescale (hx : x ∈ L.rational) (g : Degree 1 F)
    (bd : L.Bounded O F) (e : O.valuation (N.δ 1 F v (k • x)) ≤ μ) :
    O.valuation (N.δ (k^2) (fun z => F (k • z)) v x) ≤ μ := by
  have a := g.D_rescale k v x
  rw [mul_one] at a
  rw [δ,a,Nat.cast_pow,show (k:ℂ) * D 1 F v (k • x) - k ^ 2 * N.G v x * F (k • x) =
    k * (N.δ 1 F v (k • x) - (k * N.G v x - N.G v (k • x)) * F (k • x)) by
      rw [δ,Nat.cast_one]; ring]
  exact val_mul' (val_nat O k) (O.valuation.map_sub_le e
    (val_mul (h.G_nsmul T hx k) (bd _ (L.rational.nsmul_mem hx k))))

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.rescale
