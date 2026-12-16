module

public import BitGenusCMTangent

@[expose] public section

/-! If the tangent action contracts by p, the pullback has zero corrected derivative modulo the maximal ideal. -/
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


variable {N} {x y v : V} {μ : O.ValueGroup} {m n k : ℕ} {F H : V → ℂ}

variable {p : ℕ} (S : L.Similitude p)

def Horizontal (N : L.Normalized O) (n : ℕ) (F : V → ℂ) :=
  ∀ v, N.Tests v 1 → ∀ x ∈ L.rational, O.valuation (N.δ n F v x) < 1

def Contract (N : L.Normalized O) (S : L.Similitude p) :=
  ∀ v, N.Tests v 1 → N.Tests (S.A v) (O.valuation p)

variable (T : N.Frame) (h : N.Contract S)
include T h

theorem gauge_bound (hv : N.Tests v 1) (hx : x ∈ L.rational) :
    O.valuation (N.G (S.A v) (S.A x) - p * N.G v x) ≤ 1 := by
  have ax := linear_rat _ S.period hx
  obtain ⟨P,g,u⟩ := N.pair_at T.two T.good ax
  have e := hv.control T ((show Even 2 by decide).mul_left p) (g.pull S) hx
  have f := (h v hv).control T (by decide : Even 2) g ax
  have a := O.valuation.map_sub_le e (f.trans (val_nat O _))
  rw [δ,δ,g.hol.D_pull,Nat.cast_mul,show D 2 P (S.A v) (S.A x) - ↑p * ↑(2:ℕ) * N.G v x * P (S.A x) -
    (D 2 P (S.A v) (S.A x) - ↑(2:ℕ) * N.G (S.A v) (S.A x) * P (S.A x)) =
    2 * (N.G (S.A v) (S.A x) - p * N.G v x) * P (S.A x) by push_cast; ring,
    map_mul,u,mul_one,map_mul,T.two,one_mul] at a
  exact a

theorem gauge_strict [NeZero p] (hp : O.valuation p < 1) (hv : N.Tests v 1) (hx : x ∈ L.rational) :
    O.valuation (N.G (S.A v) (S.A x) - p * N.G v x) < 1 := by
  let y := divV p x
  have hy : y ∈ L.rational := divV_rat hx
  have e : p • y = x := mul_divV x
  have a := (h v hv).G_nsmul T (linear_rat _ S.period hy) p
  rw [← map_nsmul,e] at a
  have b := hv.G_nsmul T hy p
  rw [e] at b
  have c := val_lt_mul hp (gauge_bound S T h hv hy)
  have f := O.valuation.map_add_lt (O.valuation.map_sub_lt c (a.trans_lt hp)) (val_lt_mul hp b)
  convert f using 2
  ring

theorem horizontal_pull [NeZero p] (hp : O.valuation p < 1) (hn : Even n)
    (lev : L.Level O n F) : N.Horizontal (p*n) (fun z => F (S.A z)) := by
  intro v hv z hz
  have a := (h v hv).control T hn lev (linear_rat _ S.period hz)
  have b := val_lt_mul (val_mul_lt (val_nat O n) (gauge_strict S T h hp hv hz))
    (lev.bound _ (linear_rat _ S.period hz))
  rw [δ,lev.hol.D_pull,Nat.cast_mul]
  rw [δ] at a
  convert O.valuation.map_add_lt (a.trans_lt hp) b using 2
  ring

omit h in
theorem horizontal_power (hp : O.valuation p < 1) (hn : Even n) (lev : L.Level O n F) :
    N.Horizontal (n*p) (fun z => F z ^ p) := by
  intro v hv z hz
  rw [δ_pow lev.hol]
  exact val_lt_mul (val_lt_mul hp ((lev.pow _).bound _ hz)) (hv.control T hn lev hz)

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.horizontal_pull
