module

public import BitGenusCMGridPhases

@[expose] public section

/-! The recovered scalar respects the original integral polarization
with multiplier equal to the square of its denominator. -/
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
open BitGenusRosati
variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
namespace PeriodicIso
variable (u : PeriodicIso P Q)

theorem scaled_pairing {c : LPPIntegralClass.CM p a b} (h : Sends J I c) {m : ℕ}
    (e : h.induced = m • u.iso.symm.toAddMonoidHom) (x y : J.1.ideal) :
    pol R I (h.lattice x) (h.lattice y) = pol R J (m • x) (m • y) := by
  let L := surface D J
  let S := surface D I
  let z := adjoint R h.lattice (h.lattice x)
  have a : S.dual (h.lattice x) (h.lattice y) = L.dual z y :=
    (adjoint_spec R h.lattice (h.lattice x) y).symm
  have b : L.dual (m • x) (m • y) = L.dual ((m*m) • x) y := by
    simp only [map_nsmul,LinearMap.smul_apply,mul_smul]
  change S.dual (h.lattice x) (h.lattice y) = L.dual (m • x) (m • y)
  rw [a,b,← sub_eq_zero]
  apply vanish_dyadic
  intro r
  have w : D.place.V.valuation ((2^r:ℕ):ℂ) = 1 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,map_pow,(frame D J).two,one_pow]
  have q := u.grid_phases h e r x y
  have t := S.phasePair_congr L D.place.V (2^r) _ _ _ _ a
  have v := L.phasePair_congr L D.place.V (2^r) _ _ _ _ b
  have p := L.phasePair_dvd D.place.V (2^r) w _ _ _ (t.symm.trans (q.trans v))
  rwa [Nat.cast_pow,Nat.cast_ofNat] at p

theorem scaled_adjoint {c : LPPIntegralClass.CM p a b} (h : Sends J I c) {m : ℕ}
    (e : h.induced = m • u.iso.symm.toAddMonoidHom) (x : J.1.ideal) :
    adjoint R h.lattice (h.lattice x) = (m*m) • x := by
  apply (pol R J).injective
  apply LinearMap.ext
  intro y
  rw [adjoint_spec,u.scaled_pairing h e]
  simp only [map_nsmul,LinearMap.smul_apply,mul_smul]

end PeriodicIso
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.PeriodicIso.scaled_adjoint
