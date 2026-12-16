module

public import BitGenusWittCM
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section

/-! Identify the ring ℤ[F,V] inside the integral lattice endomorphisms
with the actual order. Its complex characters extend to the quartic field. -/
noncomputable section
namespace BitGenusDeligneRing
open BitGenusWittCM LPPActualPicard LPPNativeDeligne LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPIntegralTrace
open LPPIntegralFrobenius LPPTraceDualLattice LPPDeligneFrobenius LPPPositiveCMType
open LPPQuadraticOrder (gen basis basisZero basisOne)
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000
variable {p : ℕ} {a b : ℤ}

theorem quadratic {A : Type} [CommRing A] [Nontrivial A] (t n : A)
    (x : LPPQuadraticOrder.Order t n) :
    ∃ u v : A, x = algebraMap A _ u + algebraMap A _ v * gen t n := by
  refine ⟨(basis t n).repr x 0, (basis t n).repr x 1, ?_⟩
  have h := (basis t n).sum_repr x
  rw [Fin.sum_univ_two,basisZero,basisOne,Algebra.smul_def,mul_one,Algebra.smul_def] at h
  exact h.symm

theorem generate (p : ℕ) (a b : ℤ) (T : Subring (Order p a b))
    (hF : unitRoot (p:ℤ) a b ∈ T) (hV : conjugateRoot (p:ℤ) a b ∈ T) :
    ∀ x, x ∈ T := by
  have real (t : RealOrder a b) : rMap (p:ℤ) a b t ∈ T := by
    obtain ⟨u,v,rfl⟩ := quadratic a b t
    rw [map_add, map_mul, ← rootSum]
    have cast (z : ℤ) : rMap (p:ℤ) a b (algebraMap ℤ (RealOrder a b) z) ∈ T := by
      change rMap (p:ℤ) a b (z : RealOrder a b) ∈ T
      rw [map_intCast]
      rw [← map_intCast T.subtype z]
      exact (z : T).property
    exact T.add_mem (cast u) (T.mul_mem (cast v) (T.add_mem hF hV))
  intro x
  obtain ⟨u,v,rfl⟩ := quadratic (gen a b) (zMap a b p) x
  exact T.add_mem (real u) (T.mul_mem (real v) hF)

variable (I : Pairs p a b)

def action : Order p a b →+* Module.End ℤ I.1.ideal :=
  (Algebra.lsmul ℤ ℤ I.1.ideal : Order p a b →ₐ[ℤ] Module.End ℤ I.1.ideal).toRingHom

def generated : Subring (Module.End ℤ I.1.ideal) :=
  Subring.closure {frobeniusI p a b I.1.ideal,verschiebungI p a b I.1.ideal}

theorem range : (action I).range = generated I := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact generate p a b ((generated I).comap (action I))
      (Subring.subset_closure (Set.mem_insert _ _))
      (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) x
  · apply Subring.closure_le.mpr
    rintro x (rfl | rfl)
    · exact ⟨unitRoot (p:ℤ) a b,rfl⟩
    · exact ⟨conjugateRoot (p:ℤ) a b,rfl⟩

theorem faithful (R : Regular p a b) : Function.Injective (action I) := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let e := (quarticEquiv R.large R.box R.regular).symm
  let x := latticeBasis R I 0
  have nz : e (x.val) ≠ 0 := fun h => (latticeBasis R I).ne_zero 0
    (Subtype.ext (e.injective (h.trans (map_zero e).symm)))
  intro u v h
  have eq := congrArg (fun g : Module.End ℤ I.1.ideal => (g x).val) h
  change ((u • x : I.1.ideal) : CM p a b) = ((v • x : I.1.ideal) : CM p a b) at eq
  rw [Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,Algebra.smul_def,Algebra.smul_def] at eq
  have hh := congrArg e eq
  rw [map_mul,map_mul] at hh
  exact includeInjective (p:ℤ) a b (e.injective (mul_right_cancel₀ nz hh))

def act : Order p a b →+* generated I :=
  (action I).codRestrict (generated I) (fun x => (range I) ▸ (show action I x ∈ (action I).range from ⟨x,rfl⟩))

def equiv (R : Regular p a b) : Order p a b ≃+* generated I :=
  RingEquiv.ofBijective (act I) (by
    refine ⟨fun x y h => faithful I R (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨x,hx⟩ := (range I).ge y.property
    exact ⟨x,Subtype.ext hx⟩)

theorem extend (R : Regular p a b) (φ : Order p a b →+* ℂ) :
    ∃ e : QuarticField p a b →ₐ[ℚ] ℂ, e (pi p a b) = φ (unitRoot (p:ℤ) a b) ∧
      e (eta R.large R.box R.regular) = φ (codifferentInverse (p:ℤ) a b) := by
  let S := Algebra.algebraMapSubmonoid (Order p a b) ℤ⁰
  have hu (y : S) : IsUnit (φ y) := by
    obtain ⟨n,hn,eq⟩ := y.property
    rw [← eq]
    change IsUnit (φ (n : Order p a b))
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))
  let l : CM p a b →+* ℂ := IsLocalization.lift hu
  let Q := quarticEquiv R.large R.box R.regular
  refine ⟨l.toRatAlgHom.comp Q.toAlgHom, ?_, ?_⟩
  · change l (Q (AdjoinRoot.root _)) = _
    rw [show Q (AdjoinRoot.root _) = _ from quarticEquivRoot R.large R.box R.regular]
    exact IsLocalization.lift_eq hu _
  · change l (Q (Q.symm _)) = _
    rw [Q.apply_symm_apply]
    exact IsLocalization.lift_eq hu _

variable [Fact p.Prime] {R : Regular p a b}

theorem phi_positive (D : Common R) (φ : generated I →+* ℂ) :
    (φ (act I (codifferentInverse (p:ℤ) a b))).re = 0 ∧
    (D.place.V.valuation (φ (act I (unitRoot (p:ℤ) a b))) < 1 ↔
      0 < (φ (act I (codifferentInverse (p:ℤ) a b))).im) := by
  obtain ⟨e,hF,hι⟩ := extend R (φ.comp (act I))
  rw [RingHom.comp_apply] at hF hι
  rw [← hF, ← hι]
  exact ⟨imaginary R e,D.positive e⟩

end BitGenusDeligneRing
set_option linter.hashCommand false in
#print axioms BitGenusDeligneRing.equiv
set_option linter.hashCommand false in
#print axioms BitGenusDeligneRing.phi_positive
