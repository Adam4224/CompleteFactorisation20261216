module

public import BitGenusCMGridGraph

@[expose] public section

/-! Reduction of rationality to a quadratic bound on the graph of a single scalar. -/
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
open Projective

variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
variable {c : LPPIntegralClass.CM p a b}

theorem PeriodicIso.rational_of_growth (u : PeriodicIso P Q) (nz : c ≠ 0) (h : Sends J I c)
    (bound : Growth (tensor (coords D J) (fun z => coords D I (h.induced z)))) :
    Sends.Rational u.iso.symm.toAddMonoidHom := by
  let α := u.iso.symm.toAddMonoidHom
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by have := R.large;omega)
  refine h.of_relation R odd α nz ?_
  refine (join_law D h α).dependent (coords_law D I) (join_sep D ord h α) (coords_sep D I ord)
    (u.graph_growth h.induced bound) (coords_neg D I)
    (periodic_div J R) (two_size J R odd) (periodic_grid J R odd) (periodic_grid I R odd)
    _ (join_maps D h α) ?_
  obtain ⟨n,hn,t⟩ := u.power
  have eq (x : A J) : α ((F J)^[n] x) = (F I)^[n] (α x) := by
    apply u.iso.symm_apply_eq.mpr
    rw [t]
    exact congrArg _ (u.iso.apply_symm_apply x).symm
  obtain ⟨m,hm,y⟩ := cyclic_test J R odd ord reg I hn
  refine ⟨m,hm,fun r => ?_⟩
  obtain ⟨x,e⟩ := y r
  exact ⟨x,fun v => e _ (h.linear_power R α eq v)⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.PeriodicIso.rational_of_growth
