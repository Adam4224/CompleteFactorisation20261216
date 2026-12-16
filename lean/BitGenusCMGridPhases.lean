module

public import BitGenusCMPairedPhases
public import BitGenusCMPhaseCongruence
public import BitGenusCMRationalLift

@[expose] public section

/-! Evaluate the exchanged phases on matching dyadic representatives
of the rational scalar. -/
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

theorem divided_proj (odd : Odd p) (r : ℕ) (x : J.1.ideal) :
    (surface D J).proj ((surface D J).divided (2^r) x).val =
      points D.choice J (dyadic J R odd r x) := by
  let n : ℕ := 2^r
  have hn : n ≠ 0 := by unfold n;positivity
  change (surface D J).proj ((surface D J).divide n x) =
    torsionMap D.choice J (residue J ((n:ℚ)⁻¹ • x.val))
  rw [torsion_apply]
  apply congrArg (surface D J).proj
  apply smul_right_injective V (show (n:ℂ) ≠ 0 by exact_mod_cast hn)
  dsimp only
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,divide_mul _ hn,
    ← map_nsmul,smul_comm,unfrac (Nat.pos_of_ne_zero hn)]
  rfl

variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
namespace PeriodicIso
variable (u : PeriodicIso P Q)

theorem grid_phases {c : LPPIntegralClass.CM p a b} (h : Sends J I c) {m : ℕ}
    (e : h.induced = m • u.iso.symm.toAddMonoidHom) (r : ℕ) (x y : J.1.ideal) :
    (surface D I).phasePair D.place.V (2^r) (h.lattice x) (h.lattice y) =
    (surface D J).phasePair D.place.V (2^r) (m • x) (m • y) := by
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by have := R.large;omega)
  let n : ℕ := 2^r
  let : NeZero n := ⟨by unfold n;positivity⟩
  let X := dyadic J R odd r
  let Y := dyadic I R odd r
  have law (z : J.1.ideal) : Y (h.lattice z) = u.iso.symm (X (m • z)) := by
    have b := h.dyadic_val R odd r z
    rw [e,AddMonoidHom.smul_apply] at b
    rw [map_nsmul,map_nsmul]
    exact b.symm
  let j (z : J.1.ideal) : joint D u.iso.symm :=
    ⟨(X (m • z),(surface D J).divided n (m • z),(surface D I).divided n (h.lattice z)),
      divided_proj D J odd r _,(divided_proj D I odd r _).trans (congrArg _ (law z))⟩
  have v (z) : firstPt D u.iso.symm (n • j z) = (surface D J).period (m • z) := by
    rw [map_nsmul];exact divided_mul _ n _
  have t (z) : otherPt D u.iso.symm (n • j z) = (surface D I).period (h.lattice z) := by
    rw [map_nsmul];exact divided_mul _ n _
  have w := u.phase_pair (j x) (j y) (NeZero.pos n) ⟨_,v x⟩ ⟨_,v y⟩ ⟨_,t x⟩ ⟨_,t y⟩
  rw [v,t] at w
  exact w

end PeriodicIso
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.PeriodicIso.grid_phases
