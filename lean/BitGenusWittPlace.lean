module

public import BitGenusWittComplex
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

/-! A Witt embedding realizing an arbitrary pair of a complex embedding
and a prime above p in a finite Galois number field. -/
noncomputable section
namespace BitGenusWittPlace
open BitGenusWittComplex NumberField Cardinal
open scoped NumberField Cardinal Pointwise
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
abbrev O := integralClosure (W p k) (Omega p k)

def reduction : W p k →+* k := WittVector.constantCoeff

theorem witt_injective : Function.Injective (algebraMap (W p k) (Omega p k)) := by
  let F := FractionRing (W p k)
  rw [IsScalarTower.algebraMap_eq (W p k) F (Omega p k)]
  exact (algebraMap F (Omega p k)).injective.comp (IsFractionRing.injective (W p k) F)

theorem over_witt : ∃ M : Ideal (O p k), M.IsPrime ∧
    M.under (W p k) = RingHom.ker (reduction p k) := by
  have inj : Function.Injective (algebraMap (W p k) (O p k)) := by
    intro x y h
    exact witt_injective p k (congrArg Subtype.val h)
  let : (RingHom.ker (reduction p k)).IsPrime := RingHom.ker_isPrime _
  apply Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
  rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]
  exact bot_le

variable {S : Type} [Field S] [NumberField S]

def liftInteger (j : S →+* Omega p k) : 𝓞 S →+* O p k where
  toFun x := ⟨j x.val,IsIntegral.map_of_comp_eq (algebraMap ℤ (W p k)) j
    (Subsingleton.elim _ _) x.property⟩
  map_one' := Subtype.ext (map_one j)
  map_mul' x y := Subtype.ext (map_mul j x.val y.val)
  map_zero' := Subtype.ext (map_zero j)
  map_add' x y := Subtype.ext (map_add j x.val y.val)

omit [NumberField S] in
theorem over_int (M : Ideal (O p k)) (over : M.under (W p k) = RingHom.ker (reduction p k))
    (j : S →+* Omega p k) :
    (M.comap (liftInteger p k j)).under ℤ = Ideal.span {(p : ℤ)} := by
  ext n
  change liftInteger p k j (algebraMap ℤ (𝓞 S) n) ∈ M ↔ _
  have eq : (liftInteger p k j).comp (algebraMap ℤ (𝓞 S)) =
      (algebraMap (W p k) (O p k)).comp (algebraMap ℤ (W p k)) := Subsingleton.elim _ _
  rw [show liftInteger p k j (algebraMap ℤ (𝓞 S) n) =
      algebraMap (W p k) (O p k) (algebraMap ℤ (W p k) n) from DFunLike.congr_fun eq n]
  change algebraMap ℤ (W p k) n ∈ M.under (W p k) ↔ _
  rw [over, RingHom.mem_ker, Ideal.mem_span_singleton]
  change (reduction p k) (n : W p k) = 0 ↔ _
  rw [map_intCast]
  exact CharP.intCast_eq_zero_iff k p n

/-- The complex map and the prime on the same algebraic closure together
specify the extension of the Witt place to the embedded splitting field. -/
structure Placement (f : S →+* ℂ) (P : Ideal (𝓞 S)) where
  j : S →+* Omega p k
  u : Omega p k ≃+* ℂ
  M : Ideal (O p k)
  prime : M.IsPrime
  witt : M.under (W p k) = RingHom.ker (reduction p k)
  complex : ∀ x, u (j x) = f x
  place : ∀ x, liftInteger p k j x ∈ M ↔ x ∈ P

variable [IsGalois ℚ S]

theorem compatible (small : #k ≤ ℵ₀) (f : S →+* ℂ) (P : Ideal (𝓞 S)) (prime : P.IsPrime)
    (over : P.under ℤ = Ideal.span {(p : ℤ)}) : Nonempty (Placement p k f P) := by
  let : CharZero (W p k) := characteristic p k
  let j : S →ₐ[ℚ] Omega p k := IsAlgClosed.lift
  obtain ⟨M,hM,hW⟩ := over_witt p k
  let Q := M.comap (liftInteger p k j.toRingHom)
  let : Q.IsPrime := hM.comap _
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨over.symm⟩
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨(over_int p k M hW j.toRingHom).symm⟩
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P Q (S ≃ₐ[ℚ] S)
  let i := j.toRingHom.comp g.toRingEquiv.toRingHom
  have count : #S ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ S).trans
    (max_le mk_le_aleph0 le_rfl)
  obtain ⟨u,hu⟩ := align count (omega_card p k small) i f
  refine ⟨⟨i,u,M,hM,hW,hu,fun x => ?_⟩⟩
  change g • x ∈ Q ↔ x ∈ P
  rw [← hg, Ideal.smul_mem_pointwise_smul_iff]

variable {p k} {f : S →+* ℂ} {P : Ideal (𝓞 S)}

def Placement.embedding (D : Placement p k f P) : W p k →+* ℂ :=
  D.u.toRingHom.comp (algebraMap (W p k) (Omega p k))

omit [NumberField S] [IsGalois ℚ S] in
theorem Placement.injective (D : Placement p k f P) : Function.Injective D.embedding :=
  D.u.injective.comp (witt_injective p k)

end BitGenusWittPlace
set_option linter.hashCommand false in
#print axioms BitGenusWittPlace.compatible
set_option linter.hashCommand false in
#print axioms BitGenusWittPlace.Placement.injective
