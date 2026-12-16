module

public import LPPPositiveCMPlace
public import LPPPolarizedUniqueness

@[expose] public section

/-! Astra 6.2. The orientation of the LPP trace functional, its
Frobenius adjoint, and positivity of the associated real trace form. -/
noncomputable section
namespace LPPDeligneTraceForm
open Polynomial LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceDualLattice LPPIntegralTrace LPPIntegralFrobenius
open LPPPolarizedTrace LPPPolarizedInvolution
open scoped Polynomial ComplexConjugate BigOperators
set_option maxHeartbeats 4900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

def lambdaTrace (p a b : ℤ) (beta : (RationalOrder p a b)ˣ)
    (t s : RationalOrder p a b) : ℚ :=
  paired p a b beta s t

theorem frobeniusAdjoint (p : ℕ) (a b : ℤ) (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (t s : RationalOrder (p:ℤ) a b) :
    lambdaTrace (p:ℤ) a b beta (rationalRoot p a b*t) s =
      lambdaTrace (p:ℤ) a b beta t (includeInt (p:ℤ) a b (conjugateRoot (p:ℤ) a b)*s) := by
  unfold lambdaTrace paired tracePair
  rw [map_mul (conjugation (p:ℤ) a b),rationalRoot,conjugationInt,integralConjRoot]
  congr 1
  ring

theorem orientedIdealDual {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b))
    (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (real : conjugation (p:ℤ) a b (beta:RationalOrder (p:ℤ) a b)=beta)
    (product : I*conjugateLattice (p:ℤ) a b I=
      Submodule.span (FullOrder (p:ℤ) a b) ({(beta:RationalOrder (p:ℤ) a b)}:Set _))
    (t : RationalOrder (p:ℤ) a b) :
    (∀s∈I,integral (lambdaTrace (p:ℤ) a b beta t s)) ↔ t∈I := by
  rw [←pairedIdealDual large box I beta product t]
  have integralNeg (c : ℚ) : integral (-c) ↔ integral c := by
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨-n,by rw [Int.cast_neg,hn,neg_neg]⟩
    · rintro ⟨n,hn⟩
      exact ⟨-n,by rw [Int.cast_neg,hn]⟩
  constructor <;> intro h s hs
  · have entry := h s hs
    rw [lambdaTrace,skew (p:ℤ) a b beta real,integralNeg] at entry
    exact entry
  · rw [lambdaTrace,skew (p:ℤ) a b beta real,integralNeg]
    exact h s hs

def quarticConj {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) : QuarticField p a b→ₐ[ℚ] QuarticField p a b :=
  let e := quarticEquiv large box r1
  e.symm.toAlgHom.comp ((conjugation (p:ℤ) a b).comp e.toAlgHom)

theorem quarticConjPi {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) :
    quarticConj large box r1 (pi p a b)=piConj large box r1 := by
  simp only [quarticConj,AlgHom.comp_apply,AlgEquiv.coe_algHom,pi,quarticEquivRoot,
    rationalRoot,conjugationInt,integralConjRoot,piConj]

theorem embedConj {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (f : QuarticField p a b→ₐ[ℚ]ℂ)
    (x : QuarticField p a b) : f (quarticConj large box r1 x)=conj (f x) := by
  let c := Complex.conjAe.toAlgHom.restrictScalars ℚ
  have eq : f.comp (quarticConj large box r1)=c.comp f := by
    apply AdjoinRoot.algHom_ext
    change f (quarticConj large box r1 (pi p a b))=conj (f (pi p a b))
    rw [quarticConjPi,complexConjugate large box r1]
  exact DFunLike.congr_fun eq x

theorem positiveNormTrace {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (beta : (QuarticField p a b)ˣ) (x : QuarticField p a b) (x0 : x≠0)
    (positive : ∀f : QuarticField p a b→ₐ[ℚ]ℂ,
      0<(f (beta:QuarticField p a b)).re) :
    0<Algebra.trace ℚ (QuarticField p a b)
      ((↑beta⁻¹ : QuarticField p a b)*x*quarticConj large box r1 x) := by
  classical
  let K := QuarticField p a b
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual large box r1⟩
  letI : Field K := AdjoinRoot.instField
  letI := Module.Finite.of_basis
    (AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero).basis
  letI : Nonempty (K→ₐ[ℚ]ℂ) := complexExists p a b
  let z : K := (↑beta⁻¹ : K)*x*quarticConj large box r1 x
  have zPos (f : K→ₐ[ℚ]ℂ) : 0<(f z).re := by
    have xImage : f x≠0 := fun e=>x0 (f.injective (e.trans (map_zero f).symm))
    have bImage : f (beta:K)≠0 := fun e=>(Units.ne_zero beta)
      (f.injective (e.trans (map_zero f).symm))
    have unitCast : f (↑beta⁻¹ : K)=(f (beta:K))⁻¹ := by
      simpa only [Units.val_inv_eq_inv_val] using (map_inv₀ f (beta:K))
    change 0<(f ((↑beta⁻¹ : K)*x*quarticConj large box r1 x)).re
    rw [map_mul, map_mul]
    have image : f (quarticConj large box r1 x) = conj (f x) :=
      embedConj large box r1 f x
    calc
      0 < (f (↑beta⁻¹ : K) * f x * conj (f x)).re := by
        rw [unitCast, mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.inv_re]
        exact mul_pos (div_pos (positive f) (Complex.normSq_pos.mpr bImage))
          (Complex.normSq_pos.mpr xImage)
      _ = _ := congrArg (fun w : ℂ => (f (↑beta⁻¹ : K) * f x * w).re) image.symm
  have tr : algebraMap ℚ ℂ (Algebra.trace ℚ K z)=∑f : K→ₐ[ℚ]ℂ,f z :=
    trace_eq_sum_embeddings ℂ
  have pos : 0<∑f : K→ₐ[ℚ]ℂ,(f z).re :=
    Finset.sum_pos (fun f _=>zPos f) Finset.univ_nonempty
  have trReal := congrArg Complex.re tr
  change ((Algebra.trace ℚ K z:ℚ):ℝ)=(∑f : K→ₐ[ℚ]ℂ,f z).re at trReal
  rw [show (∑f : K→ₐ[ℚ]ℂ,f z).re=∑f : K→ₐ[ℚ]ℂ,(f z).re from
    map_sum Complex.reAddGroupHom _ _] at trReal
  have realPositive : 0<((Algebra.trace ℚ K z:ℚ):ℝ) := trReal.symm ▸ pos
  exact_mod_cast realPositive

end LPPDeligneTraceForm
#print axioms LPPDeligneTraceForm.frobeniusAdjoint
#print axioms LPPDeligneTraceForm.orientedIdealDual
#print axioms LPPDeligneTraceForm.positiveNormTrace
