module

public import BitGenusCMJet

@[expose] public section

/-! The derivative tests control the ambiguity in logarithmic derivatives of translated pairs. -/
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


structure Frame : Prop where
  two : O.valuation 2 = 1
  good : ∀ x ∈ L.rational, N.good x

def G (v z : V) : ℂ := if h : Nonempty (N.Split z) then (Classical.choice h).log v else 0

variable {N} {x y v : V} {μ : O.ValueGroup}

theorem Frame.rep (B : N.Frame) (v : V) (hx : x ∈ L.rational) :
    ∃ A : N.Split x, N.G v x = A.log v := by
  have h := N.split_exists B.two B.good hx
  exact ⟨Classical.choice h, by simp only [G, h, ↓reduceDIte]⟩

theorem Tests.ambiguity (h : N.Tests v μ) (h₂ : O.valuation 2 = 1) (A B : N.Split x) :
    O.valuation (A.log v - B.log v) ≤ μ := by
  have a := A.twist h₂
  have b := B.opp.twist h₂
  have e := h.pad h₂ ((a.mul b).level (add_neg_cancel x)) 6 rfl
  rw [a.hol.D_mul b.hol,A.grad,B.opp.grad,B.log_opp,
    show A.func 0 * A.log v * B.opp.func 0 + A.func 0 * (B.opp.func 0 * -B.log v) =
      A.func 0 * B.opp.func 0 * (A.log v - B.log v) by ring,
    map_mul,map_mul,A.unit,B.opp.unit,one_mul,one_mul] at e
  exact e

theorem Tests.G_sub (h : N.Tests v μ) (B : N.Frame) (hx : x ∈ L.rational) (A : N.Split x) :
    O.valuation (N.G v x - A.log v) ≤ μ := by
  obtain ⟨C,e⟩ := B.rep v hx
  rw [e]
  exact h.ambiguity B.two C A

theorem Tests.G_add (h : N.Tests v μ) (T : N.Frame) (hx : x ∈ L.rational) (hy : y ∈ L.rational) :
    O.valuation (N.G v x + N.G v y - N.G v (x+y)) ≤ μ := by
  obtain ⟨A,ea⟩ := T.rep v hx
  obtain ⟨B,eb⟩ := T.rep v hy
  obtain ⟨C,ec⟩ := T.rep v (L.rational.add_mem hx hy)
  rw [ea,eb,ec]
  have a := A.twist T.two
  have b := B.twist T.two
  have c := C.opp.twist T.two
  have e := h.pad T.two (((a.mul b).mul c).level (add_neg_cancel _)) 5 rfl
  rw [(a.hol.mul b.hol).D_mul c.hol,a.hol.D_mul b.hol,A.grad,B.grad,C.opp.grad,C.log_opp,
    show (A.func 0 * A.log v * B.func 0 + A.func 0 * (B.func 0 * B.log v)) * C.opp.func 0 +
      A.func 0 * B.func 0 * (C.opp.func 0 * -C.log v) =
      A.func 0 * B.func 0 * C.opp.func 0 * (A.log v + B.log v - C.log v) by ring,
    map_mul,map_mul,map_mul,A.unit,B.unit,C.opp.unit,one_mul,one_mul,one_mul] at e
  exact e

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.G_add
