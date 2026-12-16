module

public import LPPWeilPrimePlace

@[expose] public section

/-! Astra 6.2. The explicit positive CM embeddings for the actual
ordinary Weil quartic come from the same prime of its splitting field. -/
noncomputable section
namespace LPPPositiveCMPlace
open Polynomial LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing LPPWeilGaloisQuartic
open LPPQuarticRealSubfield LPPPositiveCMType LPPWeilPrimePlace
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 4300000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

def rootMap {p : ℕ} {a b : ℤ} (f : Splitting p a b→ₐ[ℚ]ℂ)
    (z : Roots p a b) : (Quartic p a b).rootSet ℂ :=
  ⟨f z,mem_rootSet.mpr ⟨(monic p a b).ne_zero,by
    rw [aeval_algHom_apply,(mem_rootSet.mp z.property).2,map_zero]⟩⟩

theorem rootMapSurj {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (f : Splitting p a b→ₐ[ℚ]ℂ) :
    Function.Surjective (rootMap f) := by
  have c : Fintype.card ((Quartic p a b).rootSet ℂ)=4 := by
    rw [card_rootSet_eq_natDegree (LPPWeilIrreducible.actual large box r1).separable
      (IsAlgClosed.splits _),LPPWeilRootPairing.natDegree]
  exact ((Fintype.bijective_iff_injective_and_card (rootMap f)).mpr
    ⟨fun x y eq=>Subtype.ext (f.injective (congrArg Subtype.val eq)),
      (rootsCard large box r1).trans c.symm⟩).2

theorem rootEmbedPi {p : ℕ} {a b : ℤ} (x : Roots p a b) :
    rootEmbed x (pi p a b)=(x:Splitting p a b) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem factorsThrough {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (f : Splitting p a b→ₐ[ℚ]ℂ)
    (e : QuarticField p a b→ₐ[ℚ]ℂ) :
    ∃z : Roots p a b,f.comp (rootEmbed z)=e := by
  have z : e (pi p a b)∈(Quartic p a b).rootSet ℂ := by
    refine mem_rootSet.mpr ⟨(monic p a b).ne_zero,?_⟩
    rw [aeval_algHom_apply,pi,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero]
  obtain ⟨x,hx⟩ := rootMapSurj large box r1 f ⟨e (pi p a b),z⟩
  refine ⟨x,?_⟩
  apply AdjoinRoot.algHom_ext
  change f (rootEmbed x (pi p a b))=e (pi p a b)
  rw [rootEmbedPi]
  exact congrArg Subtype.val hx

theorem positivePhysicalPlace {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (r2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (prime : p.Prime) (ord : ¬(p:ℤ)∣b) :
    ∃(f : Splitting p a b→ₐ[ℚ]ℂ) (x y : Roots p a b) (P : Ideal (Integers p a b)),
      P.IsPrime ∧ P.comap (algebraMap ℤ (Integers p a b))=rationalPrime p ∧
      integerRoot x∈P ∧ integerRoot y∈P ∧
      integerRoot (partner prime.ne_zero x)∉P ∧ integerRoot (partner prime.ne_zero y)∉P ∧
      0<(f (rootEmbed x (eta large box r1))).im ∧
      0<(f (rootEmbed y (eta large box r1))).im ∧ (f y).re<(f x).re := by
  let f : Splitting p a b→ₐ[ℚ]ℂ := IsAlgClosed.lift
  obtain ⟨e,d,ep,dp,ed⟩ := positiveTwo large box r1
  obtain ⟨x,hx⟩ := factorsThrough large box r1 f e
  obtain ⟨y,hy⟩ := factorsThrough large box r1 f d
  have imageX : f x=e (pi p a b) := by
    have h := DFunLike.congr_fun hx (pi p a b)
    change f (rootEmbed x (pi p a b))=_ at h
    rwa [rootEmbedPi] at h
  have imageY : f y=d (pi p a b) := by
    have h := DFunLike.congr_fun hy (pi p a b)
    change f (rootEmbed y (pi p a b))=_ at h
    rwa [rootEmbedPi] at h
  have physical : (f y).re<(f x).re := by rw [imageX,imageY]; exact ed
  have yx : y≠x := fun h=>by rw [h] at physical; exact lt_irrefl _ physical
  have ym : y≠partner prime.ne_zero x := by
    intro eq
    rw [eq,partnerComplex large box,Complex.conj_re] at physical
    exact lt_irrefl _ physical
  obtain ⟨P,hP,liesOver,xP,yP,mX,mY⟩ := prescribedPlace large box r1 r2 prime ord x y yx ym
  refine ⟨f,x,y,P,hP,liesOver,xP,yP,mX,mY,?_,?_,physical⟩
  · change 0<((f.comp (rootEmbed x)) (eta large box r1)).im
    rwa [hx]
  · change 0<((f.comp (rootEmbed y)) (eta large box r1)).im
    rwa [hy]

end LPPPositiveCMPlace
#print axioms LPPPositiveCMPlace.rootMapSurj
#print axioms LPPPositiveCMPlace.positivePhysicalPlace
