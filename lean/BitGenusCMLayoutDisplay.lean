module

public import BitGenusCMLayoutChords
public import BitGenusCMLayoutWeight

@[expose] public section

/-! Odd sections in the common parameter. The scaling at the
distinguished branch is harmless since every odd section vanishes there. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open BitGenusThetaSections BitGenusCurveDescent

open Polynomial
open scoped Polynomial

namespace Layout
variable {D J ord reg} {P : Chart D J ord reg} {b₀ u v : Closure p} (L : Layout P b₀ u v)

theorem square {s : Closure p} (n : L.poly s ≠ 0) :
    ∃ U : Quartet (surface D J), quart D J ord reg U.rev = -quart D J ord reg U ∧
      ∃ c : κ D.place.V, c ≠ 0 ∧ ∀ z, quart D J ord reg U z ^ 2 =
        c * (L.frame.w z ^ 2)^2 * (branchValue L.poly (L.q z) *
          linearValue (residueEmbedding D) s (L.q z)^2) := by
  obtain ⟨x,hx⟩ := L.frame.onto (some s)
  have nx : (thetaSet D J ord reg).flip x ≠ x := by
    intro h
    have eq := (L.ram _).mp h
    rw [show L.q x = some s from hx,branchValue] at eq
    exact n eq
  obtain ⟨U,hU,c,hc,sq⟩ := nodal D J ord reg P.line L.order nx
  have odd := quart_odd D J ord reg P.line L.order.x
    (branch_inj D J ord reg P.line L.order) (fun i => (L.order.a i).property)
    U (fun i => (hU _).mpr (.inl (L.order.a i).property))
  have ne (i) : L.roots i ≠ s := fun h => n ((L.zero _).mpr ⟨i,h⟩)
  obtain ⟨d,hd,one⟩ := L.first 0
  obtain ⟨g,hg,two⟩ := L.second 1 (L.node 2) (L.injective.ne (by decide))
  obtain ⟨m,hm,three⟩ := L.second 3 hx (ne 3)
  obtain ⟨l,hl,four⟩ := L.second 4 ((L.same x).trans hx) (ne 4)
  refine ⟨U,odd,c*d*g*m*l,mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hc hd) hg) hm) hl,fun z => ?_⟩
  cases h : L.q z with
  | none =>
    rw [(L.pole _).mp h,(hU _).mpr (.inl L.r.property),branchValue]
    simp
  | some t =>
    rw [sq,one _ _ h,two _ _ h,three _ _ h,four _ _ h]
    simp only [branchValue,linearValue,poly,branchPoly,eval_mul,eval_sub,eval_X,eval_C,map_mul]
    ring

theorem odd (s : Closure p) (n : L.poly s ≠ 0) :
    ∃ f ∈ L.W, (∀ z, f ((thetaSet D J ord reg).flip z) = -f z) ∧
      ∀ z, f z ^ 2 = branchValue L.poly (L.q z) * linearValue (residueEmbedding D) s (L.q z)^2 := by
  obtain ⟨U,rev,c,hc,law⟩ := L.square n
  let := residue_closed D.place.V
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  let f := fun z => quart D J ord reg U z / (d * L.frame.w z ^ 2)
  refine ⟨f,?_,fun z => ?_,fun z => ?_⟩
  · apply Submodule.mem_comap.mpr
    have e : L.weightMap f = d⁻¹ • quart D J ord reg U := by
      funext z
      change L.frame.w z ^ 2 * (quart D J ord reg U z / (d * L.frame.w z ^ 2)) = d⁻¹ * _
      rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ (L.frame.weight z)),
        div_eq_inv_mul]
    rw [e]
    exact (spaceFour D J ord reg).smul_mem _ (quart_mem D J ord reg _)
  · unfold f
    rw [quart_flip D J ord reg P.line,rev,Pi.neg_apply,L.weight_flip,mul_pow,
      mul_left_comm d,mul_div_mul_left _ _ (pow_ne_zero _ (show flipScale D J ord reg z ≠ 0 from (sec_flip D J ord reg z).choose_spec.1)),neg_div]
  unfold f
  rw [div_pow,mul_pow,hd,law,mul_div_cancel_left₀ _ (mul_ne_zero hc
    (pow_ne_zero _ (pow_ne_zero _ (L.frame.weight z))))]

def display : Display (thetaSet D J ord reg).S (residueEmbedding D) L.poly where
  q := L.q
  i := (thetaSet D J ord reg).flip
  W := L.W
  onto := L.frame.onto
  fibers := L.fibers
  invol := (thetaSet D J ord reg).flip_flip
  ram := L.ram
  small := L.small
  quad a b c d _ _ := L.quad a b c d
  odd := L.odd
  many := L.many
  two := by
    have h := (map_ne_zero_iff (residueEmbedding D) (residueEmbedding D).injective).mpr
      (BitGenusTheta.two R.large)
    rw [map_ofNat] at h
    exact h

end Layout
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Layout.display
