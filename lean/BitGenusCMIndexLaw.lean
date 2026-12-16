module

public import BitGenusCMEmbedding

@[expose] public section

/-! The projective coordinates realize the level-four sections, with period shifts by constant scalars. -/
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

theorem coord_tau (T : N.Frame) (x : Q L) (i : M) :
    N.coord x i = red O (τ (half (L.ι i)) N.f.unitary (x.val+x.val)) := by
  have e : rho O (L.period i) (-x) = rho O (L.hpoint i) (-(x+x)) := by
    rw [← L.hp_twice i,rho_add,neg_add,rho_add']
  rw [coord,e]
  exact (red_mul (val_phase O (L.hpoint i).property (-(x+x)).property).le
    (N.integral T.two (x+x+L.hpoint i).property)).symm

theorem coord_grade (T : N.Frame) (i : M) :
    L.Grade O 4 (fun x => N.coord x i) := by
  refine ⟨by decide,_,square_basis_level N T.two (by decide : Even 2) i,?_⟩
  funext x
  rw [N.coord_tau T,← two_smul ℕ x.val]
  rfl

theorem coord_index (T : N.Frame) (i j : M) :
    ∃ d : κ O, d ≠ 0 ∧ ∀ x, N.coord x i = d * N.coord x (i+2 • j) := by
  obtain ⟨a,ha,e⟩ := Similitude.offset_scalar (N := N) (L.hpoint i).property j
  refine ⟨red O a,red_ne ha,fun x => ?_⟩
  rw [N.coord_tau T,N.coord_tau T,map_add,map_nsmul,two_smul,half_add,half_twice]
  have h := L.rational.add_mem (L.hpoint i).property (L.rational_period j)
  rw [show half (L.ι i) = (L.hpoint i).val from rfl,e,red_mul ha.le]
  rw [translate_val h (L.rational.add_mem x.property x.property)]
  exact N.integral T.two (L.rational.add_mem (x+x).property h)
end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.coord_index
