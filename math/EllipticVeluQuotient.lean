module

public import EllipticVeluDescent

@[expose] public section

/-! Astra 6.2. A verified geometric realization of Vélu's coordinate
formula automatically has the exact retained kernel, commutes with the
ground-field Frobenius and has the same physical point count. -/
noncomputable section
namespace EllipticVeluQuotient
open GuardedEllipticArithmetic WeierstrassCurve.Affine
open EllipticFrobeniusGroup EllipticVeluDescent
open EllipticQuotientTorsion (Coords)
open EllipticLocalLatticeGlue EllipticPrimeLocalBasis
open scoped Classical BigOperators WeierstrassCurve.Affine Matrix
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12500

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p}
variable (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)

include stable in
theorem existsCoefficients : ∃ M : ZMod p×ZMod p,
    algebraMap (ZMod p) K M.1=(coefficients G).1 ∧ algebraMap (ZMod p) K M.2=(coefficients G).2 := by
  obtain ⟨a',b',aEq,bEq⟩ := ground G stable
  exact ⟨(a',b'),aEq,bEq⟩

def groundValues : ZMod p×ZMod p := Classical.choose (existsCoefficients G stable)

theorem groundValues_spec :
    algebraMap (ZMod p) K (groundValues G stable).1=(coefficients G).1 ∧
      algebraMap (ZMod p) K (groundValues G stable).2=(coefficients G).2 :=
  Classical.choose_spec (existsCoefficients G stable)

/-- The isolated geometric existence input after obtaining the ground
coefficients and writing the genuine pointed coordinate formula. -/
structure Decoded where
  smooth : (model (groundValues G stable).1 (groundValues G stable).2).Δ≠0
  map : Points K a b →+ Points K (groundValues G stable).1 (groundValues G stable).2
  onto : Function.Surjective map
  coordinate : ∀ P,coordinates (map P)=raw G P

theorem Decoded.kernel (D : Decoded G stable) : D.map.ker=G := by
  ext P
  change D.map P=0 ↔ P∈G
  rw [←infinity_iff,D.coordinate,rawInfinity]

private theorem coordinatesInjective {W : WeierstrassCurve.Affine K} :
    Function.Injective (coordinates (W:=W)) := by
  intro P Q h
  cases P <;> cases Q
  · rfl
  · cases h
  · cases h
  · simp only [Point.some.injEq]
    simpa only [coordinates,RawPoint.affine.injEq] using h

theorem Decoded.commutes (D : Decoded G stable) (P : Points K a b) :
    D.map (frob K a b P)=frob K (groundValues G stable).1 (groundValues G stable).2 (D.map P) := by
  apply coordinatesInjective
  rw [D.coordinate,frobCoordinates,D.coordinate,rawFrobenius G stable]

theorem Decoded.physicalOrder (D : Decoded G stable) (smooth : (model a b).Δ≠0)
    (t : ℤ) (nz : (p:ℤ)+1-t≠0) {ι : Type*} (lifts : ι → (Coords →+ Points K a b))
    (action : ∀ ℓ v,lifts ℓ (rational (companion p t) *ᵥ v)=frob K a b (lifts ℓ v))
    (support : G≤⨆ℓ,(lifts ℓ).range) :
    Nat.card (model a b).toAffine.Point=
      Nat.card (model (groundValues G stable).1 (groundValues G stable).2).toAffine.Point := by
  letI : Finite D.map.ker := by rw [D.kernel]; infer_instance
  exact EllipticQuotientOrder.physical smooth D.smooth t nz D.map D.onto D.commutes lifts action
    (by rwa [D.kernel])

end EllipticVeluQuotient
set_option linter.hashCommand false in
#print axioms EllipticVeluQuotient.Decoded.physicalOrder
