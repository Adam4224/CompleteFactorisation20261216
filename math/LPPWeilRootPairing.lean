module

public import LPPPositiveCMType
public import Mathlib.FieldTheory.PolynomialGaloisGroup

@[expose] public section

/-! Astra 6.2. The actual four roots, their algebraic complex-conjugate
pairing in the splitting field, and the Galois action on the pairs. -/
noncomputable section
namespace LPPWeilRootPairing
open Polynomial LPPWeilBox LPPWeilFieldModel
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

abbrev Splitting (p : ℕ) (a b : ℤ) := (Quartic p a b).SplittingField

abbrev Roots (p : ℕ) (a b : ℤ) := (Quartic p a b).rootSet (Splitting p a b)

theorem monic (p : ℕ) (a b : ℤ) : (Quartic p a b).Monic :=
  (LPPWeilSupply.monicQuartic p a b).1.map _

theorem natDegree (p : ℕ) (a b : ℤ) : (Quartic p a b).natDegree=4 := by
  rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from
    Int.cast_injective)]
  exact (LPPWeilSupply.monicQuartic p a b).2

theorem rootsCard {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) :
    Fintype.card (Roots p a b)=4 := by
  rw [card_rootSet_eq_natDegree (LPPWeilIrreducible.actual large box regular).separable
    (SplittingField.splits _),natDegree]

theorem quarticEval {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (p : ℕ) (a b : ℤ) (z : E) :
    aeval z (Quartic p a b)=(z^2+(p:E))^2-(a:E)*z*(z^2+(p:E))+(b:E)*z^2 := by
  rw [aeval_def,eval₂_map]
  have maps : (algebraMap ℚ E).comp (Int.castRingHom ℚ)=Int.castRingHom E :=
    Subsingleton.elim _ _
  rw [maps]
  simp only [weilPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X]
  rw [show (Int.castRingHom E) (p:ℤ)=(p:E) by exact Int.cast_natCast p]
  rfl

theorem rootEq {p : ℕ} {a b : ℤ} (z : Roots p a b) :
    ((z:Splitting p a b)^2+(p:Splitting p a b))^2-
      (a:Splitting p a b)*z*((z:Splitting p a b)^2+(p:Splitting p a b))+
      (b:Splitting p a b)*(z:Splitting p a b)^2=0 := by
  rw [←quarticEval]
  exact (mem_rootSet.mp z.property).2

theorem rootNonzero {p : ℕ} {a b : ℤ} (p0 : p≠0) (z : Roots p a b) :
    (z:Splitting p a b)≠0 := by
  intro e
  have eq := rootEq z
  rw [e] at eq
  simp at eq
  exact p0 eq

theorem rootTraceEq {p : ℕ} {a b : ℤ} (p0 : p≠0) (z : Roots p a b) :
    let E := Splitting p a b
    let t : E := (z:E)+(p:E)/z
    t^2-(a:E)*t+(b:E)=0 := by
  let E := Splitting p a b
  have Z : (z:E)≠0 := rootNonzero p0 z
  let w : E := (p:E)/z
  have wz : w*z=p := div_mul_cancel₀ _ Z
  have hZ : (z:E)^2+(p:E)=(z+w)*z := by linear_combination -wz
  change ((z:E)+w)^2-(a:E)*(z+w)+(b:E)=0
  apply (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 2 Z)
  calc
    _ = ((z:E)^2+(p:E))^2-(a:E)*z*((z:E)^2+(p:E))+(b:E)*(z:E)^2 := by
      rw [hZ]
      ring
    _ = 0 := rootEq z

def partner {p : ℕ} {a b : ℤ} (p0 : p≠0) (z : Roots p a b) : Roots p a b := by
  let E := Splitting p a b
  let w : E := (p:E)/z
  have wz : w*z=p := div_mul_cancel₀ _ (rootNonzero p0 z)
  have hW : w^2+(p:E)=(z+w)*w := by linear_combination -wz
  have quad : ((z:E)+w)^2-(a:E)*(z+w)+(b:E)=0 := rootTraceEq p0 z
  refine ⟨w,mem_rootSet.mpr ⟨(monic p a b).ne_zero,?_⟩⟩
  rw [quarticEval,hW]
  linear_combination w^2*quad

theorem partnerValue {p : ℕ} {a b : ℤ} (p0 : p≠0) (z : Roots p a b) :
    (partner p0 z:Splitting p a b)=(p:Splitting p a b)/z := rfl

theorem partnerInvolutive {p : ℕ} {a b : ℤ} (p0 : p≠0) :
    Function.Involutive (partner (p:=p) (a:=a) (b:=b) p0) := by
  intro z
  apply Subtype.ext
  rw [partnerValue,partnerValue,div_div_eq_mul_div,mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr p0)]

theorem partnerComplex {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (p0 : p≠0) (f : Splitting p a b→ₐ[ℚ]ℂ) (z : Roots p a b) :
    f (partner p0 z)=conj (f z) := by
  have root : (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) (f z)=0 := by
    rw [LPPWeilIrreducible.directEval,←quarticEval]
    rw [aeval_algHom_apply,(mem_rootSet.mp z.property).2,map_zero]
  have sz : f (z:Splitting p a b)≠0 := by
    intro eq
    exact rootNonzero p0 z (f.injective (eq.trans (map_zero f).symm))
  rw [partnerValue,map_div₀,map_natCast]
  apply (div_eq_iff sz).mpr
  rw [mul_comm,Complex.mul_conj,LPPWeilOrderChoice.complexRootNorm large box root,
    Complex.ofReal_natCast]

theorem partnerNe {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (p0 : p≠0) (z : Roots p a b) : partner p0 z≠z := by
  let f : Splitting p a b→ₐ[ℚ]ℂ := IsAlgClosed.lift
  have root : (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) (f z)=0 := by
    rw [LPPWeilIrreducible.directEval,←quarticEval,aeval_algHom_apply,(mem_rootSet.mp z.property).2,map_zero]
  intro e
  have i := congrArg Complex.im (partnerComplex large box p0 f z)
  rw [e,Complex.conj_im] at i
  exact LPPWeilIrreducible.nonreal large box root (by linarith only [i])

def galoisRoot {p : ℕ} {a b : ℤ} (g : (Quartic p a b).Gal)
    (z : Roots p a b) : Roots p a b :=
  ⟨g z,mem_rootSet.mpr ⟨(monic p a b).ne_zero,by
    rw [aeval_algHom_apply,(mem_rootSet.mp z.property).2,map_zero]⟩⟩

theorem galoisPartner {p : ℕ} {a b : ℤ} (p0 : p≠0) (g : (Quartic p a b).Gal)
    (z : Roots p a b) : galoisRoot g (partner p0 z)=partner p0 (galoisRoot g z) := by
  apply Subtype.ext
  change g (partner p0 z:Splitting p a b)=(partner p0 (galoisRoot g z):Splitting p a b)
  rw [partnerValue,partnerValue,map_div₀,map_natCast]
  rfl

theorem galoisTransitive {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) (x y : Roots p a b) :
    ∃g : (Quartic p a b).Gal,galoisRoot g x=y := by
  have irr := LPPWeilIrreducible.actual large box regular
  have hx := minpoly.eq_of_irreducible irr (mem_rootSet.mp x.property).2
  have hy := minpoly.eq_of_irreducible irr (mem_rootSet.mp y.property).2
  obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (Splitting p a b)).mp
    (hy.symm.trans hx)
  exact ⟨g,Subtype.ext hg⟩

theorem galoisExt {p : ℕ} {a b : ℤ} {g h : (Quartic p a b).Gal}
    (same : ∀z : Roots p a b,galoisRoot g z=galoisRoot h z) : g=h := by
  have e : g.toAlgHom=h.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet _ (Quartic p a b))
    intro z hz
    exact congrArg Subtype.val (same ⟨z,hz⟩)
  ext z
  exact DFunLike.congr_fun e z

end LPPWeilRootPairing
#print axioms LPPWeilRootPairing.rootsCard
#print axioms LPPWeilRootPairing.partnerNe
#print axioms LPPWeilRootPairing.galoisPartner
#print axioms LPPWeilRootPairing.galoisTransitive
#print axioms LPPWeilRootPairing.galoisExt
