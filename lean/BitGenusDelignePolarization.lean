module

public import BitGenusDeligneRing
public import BitGenusPowerIsometry

@[expose] public section

/-! The integral principal polarization relative to the same Witt embedding
for every Picard pair. The form and the action are on the actual ℤ-lattice. -/
noncomputable section
namespace BitGenusDelignePolarization
open BitGenusDeligneRing BitGenusWittCM BitGenusPowerIsometry
open LPPNativeDeligneConditions LPPActualPicard LPPIntegralClass LPPWeilBox
open LPPPrincipalLattice LPPIntegralTrace LPPDeligneFrobenius LPPDeligneTraceForm
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

def oriented (R : Regular p a b) (I : Pairs p a b) (x y : I.1.ideal) : ℤ :=
  principal R.large R.box R.regular I.1 x
    ((act I (codifferentInverse (p:ℤ) a b)).val y)

theorem oriented_eq (R : Regular p a b) (I : Pairs p a b) (x y : I.1.ideal) :
    (oriented R I x y : ℚ) = lambdaTrace (p:ℤ) a b I.1.beta x (iota p a b * y.val) := by
  rw [oriented,principal_eq]
  change lambdaTrace _ _ _ _ x.val ((codifferentInverse (p:ℤ) a b) • y.val) = _
  rw [Algebra.smul_def]
  rfl

/-- Comparison using the integral dual isomorphisms supplied by a principally
polarized realization. This incurs no assumption about the rational trace form. -/
def Isometry (R : Regular p a b) (I J : Pairs p a b) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ e : I.1.ideal ≃ₗ[ℤ] J.1.ideal,
    (∀ x, e (((frobeniusI p a b I.1.ideal)^n) x) = ((frobeniusI p a b J.1.ideal)^n) (e x)) ∧
    (∀ x y, principal R.large R.box R.regular J.1 (e x) (e y) =
      principal R.large R.box R.regular I.1 x y)

theorem powerIso {I J : Pairs p a b} (h : Isometry R I J) : PowerIso I.1 J.1 := by
  obtain ⟨n,pos,e,intertwine,isometry⟩ := h
  refine ⟨n,pos,e,intertwine,fun x y => ?_⟩
  exact (principal_eq R.large R.box R.regular J.1 (e x) (e y)).symm.trans
    ((congrArg (fun z : ℤ => (z:ℚ)) (isometry x y)).trans
      (principal_eq R.large R.box R.regular I.1 x y))

variable [Fact p.Prime]

structure Polarized (D : Common R) (I : Pairs p a b) : Prop where
  verified : Verified R I
  faithful : Function.Bijective (act I)
  cm : ∀ φ : generated I →+* ℂ,
    (φ (act I (codifferentInverse (p:ℤ) a b))).re = 0 ∧
    (D.place.V.valuation (φ (act I (unitRoot (p:ℤ) a b))) < 1 ↔
      0 < (φ (act I (codifferentInverse (p:ℤ) a b))).im)
  symmetric : ∀ x y, oriented R I x y = oriented R I y x
  positive : ∀ x, x ≠ 0 → 0 < oriented R I x x

theorem polarized (D : Common R) (I : Pairs p a b) (ord : ¬(p:ℤ)∣b)
    (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) : Polarized D I := by
  have h := actual R I reg Fact.out ord
  refine ⟨h,(equiv I R).bijective,phi_positive I D,fun x y => ?_,fun x nz => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [oriented_eq,oriented_eq]
    exact h.symmetric x.val y.val
  · have pos : 0 < (oriented R I x x : ℚ) := by
      rw [oriented_eq]
      exact h.positive x.val (fun hx => nz (Subtype.ext hx))
    exact_mod_cast pos

theorem simultaneous (R : Regular p a b) (ord : ¬(p:ℤ)∣b)
    (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) :
    ∃ D : Common R, ∀ I : Pairs p a b, Polarized D I := by
  obtain ⟨D⟩ := common R ord reg
  exact ⟨D,fun I => polarized D I ord reg⟩

end BitGenusDelignePolarization
set_option linter.hashCommand false in
#print axioms BitGenusDelignePolarization.simultaneous
set_option linter.hashCommand false in
#print axioms BitGenusDelignePolarization.powerIso
