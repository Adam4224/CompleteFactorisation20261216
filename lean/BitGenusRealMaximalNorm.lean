module

public import BitGenusRealCMPlaces

@[expose] public section

/-! Astra 6.2. The maximal CM norm on units, with its torsion kernel
and its exact effect on the real place logarithm. -/
noncomputable section
namespace BitGenusRealMaximalNorm

open NumberField NumberField.InfinitePlace LPPActualPicard LPPWeilBox
open LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField LPPCMMajorOrder
open LPPDeligneTraceForm LPPCMCoefficients BitGenusRealCMPlaces
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 11500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => TraceOrder a b
local notation "L" => QuarticField p a b

def traceInclusion : F→ₐ[ℚ]L := traceEmbed R.large R.box R.regular
def cmConjugation : L→ₐ[ℚ]L := quarticConj R.large R.box R.regular

theorem norm_value_exists (x : 𝓞 L) :
    ∃ y : 𝓞 F, traceInclusion R (y:F)=(x:L)*cmConjugation R (x:L) := by
  let z := (x:L)*cmConjugation R (x:L)
  obtain ⟨f⟩ := complexExists p a b
  have real : z∈realSubfield f := by
    apply (memRealSubfield f z).mpr
    change (f ((x:L)*quarticConj R.large R.box R.regular (x:L))).im=0
    rw [map_mul]
    have cj := embedConj R.large R.box R.regular f (x:L)
    calc
      _ = (f (x:L) * conj (f (x:L))).im := congrArg (fun z => (f (x:L) * z).im) cj
      _ = 0 := by rw [Complex.mul_conj] <;> rfl
  rw [←(exactRealSubfield R.large R.box R.regular f).1] at real
  obtain ⟨y,hy⟩ := real
  let e := (traceInclusion R).toRingHom.toIntAlgHom
  have intZ : IsIntegral ℤ z := x.isIntegral_coe.mul
    (x.isIntegral_coe.map (cmConjugation R).toRingHom.toIntAlgHom)
  have intY : IsIntegral ℤ y := (isIntegral_algHom_iff e (traceInclusion R).injective).mp
    (show IsIntegral ℤ (e y) from hy.symm ▸ intZ)
  exact ⟨⟨y,intY⟩,hy⟩

def normValue : 𝓞 L→*𝓞 F where
  toFun x := (norm_value_exists R x).choose
  map_one' := by
    apply RingOfIntegers.ext
    apply (traceInclusion R).injective
    change traceInclusion R ((norm_value_exists R 1).choose:F)=traceInclusion R 1
    rw [(norm_value_exists R 1).choose_spec]
    change (1:L)*cmConjugation R 1=traceInclusion R 1
    simp only [map_one,mul_one]
  map_mul' x y := by
    apply RingOfIntegers.ext
    apply (traceInclusion R).injective
    change traceInclusion R ((norm_value_exists R (x*y)).choose:F)=
      traceInclusion R (((norm_value_exists R x).choose:F)*((norm_value_exists R y).choose:F))
    rw [map_mul,(norm_value_exists R (x*y)).choose_spec,
      (norm_value_exists R x).choose_spec,(norm_value_exists R y).choose_spec]
    change ((x:L)*(y:L))*cmConjugation R ((x:L)*(y:L)) = _
    rw [map_mul]
    ac_rfl

def maximalNorm : (𝓞 L)ˣ→*(𝓞 F)ˣ := Units.map (normValue R)

theorem maximalNorm_value (u : (𝓞 L)ˣ) :
    traceInclusion R ((maximalNorm R u:𝓞 F):F)=
      ((u:𝓞 L):L)*cmConjugation R ((u:𝓞 L):L) := (norm_value_exists R (u:𝓞 L)).choose_spec

theorem kernel_torsion : (maximalNorm R).ker=Units.torsion L := by
  ext u
  rw [Units.mem_torsion]
  constructor
  · intro hu w
    have h := congrArg (fun z : (𝓞 F)ˣ => traceInclusion R ((z:𝓞 F):F))
      (show maximalNorm R u=1 from hu)
    change traceInclusion R ((maximalNorm R u:𝓞 F):F)=traceInclusion R 1 at h
    rw [maximalNorm_value,map_one] at h
    have g := congrArg w.embedding h
    rw [map_mul,map_one] at g
    have cj := embedConj R.large R.box R.regular w.embedding.toRatAlgHom ((u:𝓞 L):L)
    change w.embedding (cmConjugation R ((u:𝓞 L):L))=conj (w.embedding ((u:𝓞 L):L)) at cj
    rw [cj,Complex.mul_conj] at g
    have q := congrArg Complex.re g
    change Complex.normSq (w.embedding ((u:𝓞 L):L))=1 at q
    rw [Complex.normSq_eq_norm_sq,norm_embedding_eq] at q
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg w _) (by decide : (2:ℕ)≠0)).mp q
  · intro hu
    apply Units.ext
    apply RingOfIntegers.ext
    apply (traceInclusion R).injective
    obtain ⟨f⟩ := complexExists p a b
    apply f.injective
    change f (traceInclusion R ((maximalNorm R u:𝓞 F):F))=f (traceInclusion R 1)
    rw [maximalNorm_value,map_one,map_one,map_mul]
    change f ((u:𝓞 L):L)*f (quarticConj R.large R.box R.regular ((u:𝓞 L):L))=1
    have h : ‖f ((u:𝓞 L):L)‖=1 := hu (InfinitePlace.mk f.toRingHom)
    have cj := embedConj R.large R.box R.regular f ((u:𝓞 L):L)
    calc
      _ = f ((u:𝓞 L):L) * conj (f ((u:𝓞 L):L)) := congrArg (f ((u:𝓞 L):L) * ·) cj
      _ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow] <;> rfl

theorem norm_at_place (w : InfinitePlace L) (u : (𝓞 L)ˣ) :
    (restrictPlace R w) (maximalNorm R u)=(w u)^2 := by
  change w (traceInclusion R ((maximalNorm R u:𝓞 F):F))=(w ((u:𝓞 L):L))^2
  rw [maximalNorm_value,←norm_embedding_eq,←norm_embedding_eq,map_mul,norm_mul]
  have cj := embedConj R.large R.box R.regular w.embedding.toRatAlgHom ((u:𝓞 L):L)
  change w.embedding (cmConjugation R ((u:𝓞 L):L))=conj (w.embedding ((u:𝓞 L):L)) at cj
  rw [cj, Complex.norm_conj, pow_two]

end BitGenusRealMaximalNorm

set_option linter.hashCommand false in
#print axioms BitGenusRealMaximalNorm.kernel_torsion
