module

public import LPPTraceField
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-! Astra 6.2. In every complex embedding of the actual regular
quartic, its real subfield is exactly the identified trace field. -/
noncomputable section
namespace LPPQuarticRealSubfield
open Polynomial LPPWeilBox LPPWeilIrreducible LPPWeilFieldModel LPPTraceField
open LPPTraceDualLattice LPPIntegralTrace LPPIntegralFrobenius LPPQuadraticOrder
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 3600000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 800000
set_option synthInstance.maxSize 250

abbrev QuarticField (p : ℕ) (a b : ℤ) := AdjoinRoot (Quartic p a b)

def pi (p : ℕ) (a b : ℤ) : QuarticField p a b := AdjoinRoot.root _

theorem finrankQuartic (p : ℕ) (a b : ℤ) :
    Module.finrank ℚ (QuarticField p a b)=4 := by
  have monic : (Quartic p a b).Monic := (LPPWeilSupply.monicQuartic p a b).1.map _
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis monic.ne_zero).basis]
  simp only [Fintype.card_fin,AdjoinRoot.powerBasis_dim]
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [natDegree_map_eq_of_injective inj]
  exact (LPPWeilSupply.monicQuartic p a b).2

def piConj {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) : QuarticField p a b :=
  (quarticEquiv large box reg).symm (includeInt (p:ℤ) a b (conjugateRoot (p:ℤ) a b))

def sigma {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) : QuarticField p a b :=
  pi p a b+piConj large box reg

theorem sigmaImage {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) :
    quarticEquiv large box reg (sigma large box reg)=
      includeInt (p:ℤ) a b (rMap (p:ℤ) a b (gen a b)) := by
  rw [sigma,map_add,pi,quarticEquivRoot,piConj,AlgEquiv.apply_symm_apply,rationalRoot,
    ←map_add,rootSum]

theorem piNorm {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) :
    pi p a b*piConj large box reg=algebraMap ℚ (QuarticField p a b) p := by
  apply (quarticEquiv large box reg).injective
  rw [map_mul,pi,quarticEquivRoot,piConj,AlgEquiv.apply_symm_apply,rationalRoot,
    ←map_mul,rootProduct,AlgEquiv.commutes]
  change includeInt (p:ℤ) a b (algebraMap ℤ (FullOrder (p:ℤ) a b) (p:ℤ))=_
  simp

private theorem scalarInQuarticOrder (p : ℕ) (a b x : ℤ) :
    algebraMap ℚ (RationalOrder (p:ℤ) a b) (x:ℚ)=
      includeInt (p:ℤ) a b (rMap (p:ℤ) a b (zMap a b x)) := by
  change algebraMap ℚ (RationalOrder (p:ℤ) a b) (x:ℚ) =
    includeInt (p:ℤ) a b ((rMap (p:ℤ) a b) (x : RealOrder a b))
  simp only [map_intCast]

theorem sigmaEquation {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) :
    aeval (sigma large box reg) (TracePolynomial a b)=0 := by
  let e := quarticEquiv large box reg
  apply e.injective
  have sigmaEq := sigmaImage large box reg
  simp only [TracePolynomial,equation,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,
    AlgEquiv.commutes,map_zero]
  rw [sigmaEq,scalarInQuarticOrder,scalarInQuarticOrder,←map_pow,←map_mul,←map_sub,←map_add,
    ←map_pow,←map_mul,←map_sub,←map_add]
  have base : gen a b^2-zMap a b a*gen a b+zMap a b b=0 := by
    linear_combination genSq a b
  rw [base,map_zero,map_zero]

def traceEmbed {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) : TraceOrder a b →ₐ[ℚ] QuarticField p a b :=
  AdjoinRoot.liftAlgHom (TracePolynomial a b) (Algebra.ofId ℚ (QuarticField p a b))
    (sigma large box reg) (sigmaEquation large box reg)

theorem traceEmbedGen {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) :
    traceEmbed large box reg (trGen a b)=sigma large box reg :=
  AdjoinRoot.liftAlgHom_root (TracePolynomial a b) _ _ (sigmaEquation large box reg)

private theorem piRootComplex (p : ℕ) (a b : ℤ) (f : QuarticField p a b→ₐ[ℚ]ℂ) :
    (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) (f (pi p a b))=0 := by
  have eq : (Quartic p a b).eval₂ (algebraMap ℚ (QuarticField p a b)) (pi p a b)=0 := by
    rw [←aeval_def,pi,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  have e := hom_eval₂ (Quartic p a b) (algebraMap ℚ (QuarticField p a b))
    f.toRingHom (pi p a b)
  rw [eq,map_zero] at e
  change 0=(Quartic p a b).eval₂ (f.toRingHom.comp (algebraMap ℚ (QuarticField p a b)))
    (f (pi p a b)) at e
  rw [eval₂_map] at e
  have maps : (f.toRingHom.comp (algebraMap ℚ (QuarticField p a b))).comp
      (Int.castRingHom ℚ)=Int.castRingHom ℂ := Subsingleton.elim _ _
  exact maps ▸ e.symm

theorem piNonreal {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (f : QuarticField p a b→ₐ[ℚ]ℂ) : (f (pi p a b)).im≠0 :=
  nonreal large box (piRootComplex p a b f)

theorem discrImage {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) :
    traceEmbed large box reg (extensionDiscriminant p a b)=
      (2*pi p a b-sigma large box reg)^2 := by
  simp only [extensionDiscriminant,map_pow,map_mul,map_sub,map_ofNat,AlgHom.commutes,traceEmbedGen,sigma]
  linear_combination 4*piNorm large box reg

theorem complexConjugate {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) (f : QuarticField p a b→ₐ[ℚ]ℂ) :
    f (piConj large box reg)=conj (f (pi p a b)) := by
  have pn := piNorm large box reg
  have e := congrArg f pn
  simp only [map_mul,AlgHom.commutes,map_natCast] at e
  have root := piRootComplex p a b f
  have norm := LPPWeilOrderChoice.complexRootNorm large box root
  have π0 : f (pi p a b)≠0 := by
    intro h
    exact (nonreal large box root) (by rw [h]; rfl)
  apply mul_left_cancel₀ π0
  refine e.trans ?_
  rw [Complex.mul_conj,norm,Complex.ofReal_natCast]

theorem complexTraceReal {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (reg : ¬∃d : ℤ,d^2=deltaOne a b) (f : QuarticField p a b→ₐ[ℚ]ℂ) :
    (f (sigma large box reg)).im=0 := by
  simp only [sigma,map_add,complexConjugate large box reg,Complex.add_im,Complex.conj_im,
    add_neg_cancel]

def realSubfield {K : Type*} [Field K] [Algebra ℚ K] (f : K→ₐ[ℚ]ℂ) :
    IntermediateField ℚ K where
  carrier := {x | (f x).im=0}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp [map_mul,Complex.mul_im,hx,hy]
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp [map_add,Complex.add_im,hx,hy]
  zero_mem' := by simp
  algebraMap_mem' := by intro x; simp
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp [map_inv₀,Complex.inv_im,hx]

theorem memRealSubfield {K : Type*} [Field K] [Algebra ℚ K] (f : K→ₐ[ℚ]ℂ) (x : K) :
    x∈realSubfield f ↔ (f x).im=0 := Iff.rfl

theorem imageReal {p : ℕ} {a b : ℤ}
    [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
    (large : 8100≤p) (box : InBox p a b) (reg : ¬∃d : ℤ,d^2=deltaOne a b)
    (f : QuarticField p a b→ₐ[ℚ]ℂ) :
    (traceEmbed large box reg).fieldRange≤realSubfield f := by
  rintro _ ⟨x,rfl⟩
  let g := traceEmbed large box reg
  have expansion := coordinateExpand (a:ℚ) (b:ℚ) x
  change (f (g x)).im = 0
  rw [←expansion]
  change (f (g (algebraMap ℚ (TraceOrder a b) _+algebraMap ℚ (TraceOrder a b) _*trGen a b))).im=0
  simp [map_add,map_mul,AlgHom.commutes,g,traceEmbedGen,Complex.add_im,Complex.mul_im,
    complexTraceReal large box reg] <;> exact Or.inr (complexTraceReal large box reg f)

theorem complexExists (p : ℕ) (a b : ℤ) [Fact (Irreducible (Quartic p a b))] :
    Nonempty (QuarticField p a b →ₐ[ℚ] ℂ) := by
  have monic : (Quartic p a b).Monic := (LPPWeilSupply.monicQuartic p a b).1.map _
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis monic.ne_zero).basis
  exact ⟨IsAlgClosed.lift⟩

theorem exactRealSubfield {p : ℕ} {a b : ℤ}
    [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
    (large : 8100≤p) (box : InBox p a b) (reg : ¬∃d : ℤ,d^2=deltaOne a b)
    (f : QuarticField p a b→ₐ[ℚ]ℂ) :
    (traceEmbed large box reg).fieldRange=realSubfield f ∧
      Module.finrank ℚ (realSubfield f)=2 := by
  let K := QuarticField p a b
  letI : Field K := AdjoinRoot.instField
  let T := (traceEmbed large box reg).fieldRange
  let S := realSubfield f
  have monic : (Quartic p a b).Monic := (LPPWeilSupply.monicQuartic p a b).1.map _
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis monic.ne_zero).basis
  have eqT :
      Module.finrank ℚ T=2 :=
    ((AlgEquiv.ofInjectiveField (traceEmbed large box reg)).toLinearEquiv.finrank_eq).symm.trans
      (finrankTrace a b)
  have TS : T≤S := imageReal large box reg f
  have minS : Module.finrank ℚ T≤Module.finrank ℚ S :=
    LinearMap.finrank_le_finrank_of_injective
      (f:=(IntermediateField.inclusion (K:=ℚ) (L:=K) TS).toLinearMap)
      (IntermediateField.inclusion_injective (K:=ℚ) (L:=K) TS)
  rw [eqT] at minS
  have nonrealPi : pi p a b∉S := nonreal large box (piRootComplex p a b f)
  have SnotTop : S≠⊤ := by
    intro h
    exact nonrealPi (by rw [h]; trivial)
  have quartic : Module.finrank ℚ K=4 := finrankQuartic p a b
  have topRank : Module.finrank ℚ (⊤:IntermediateField ℚ K)=4 :=
    IntermediateField.finrank_top'.trans quartic
  have Snot4 : Module.finrank ℚ S≠4 := by
    intro eq
    exact SnotTop (IntermediateField.eq_of_le_of_finrank_eq
      (L:=K) le_top (eq.trans topRank.symm))
  have divisor : Module.finrank ℚ S∣4 :=
    ⟨Module.finrank S K,quartic.symm.trans
      (Module.finrank_mul_finrank ℚ S K).symm⟩
  have maxS := Nat.le_of_dvd (by decide : 0<4) divisor
  have Snot3 : Module.finrank ℚ S≠3 := by
    intro eq
    rw [eq] at divisor
    omega
  have rankS : Module.finrank ℚ S=2 := by omega
  exact ⟨IntermediateField.eq_of_le_of_finrank_eq (L:=K) TS (eqT.trans rankS.symm),rankS⟩

end LPPQuarticRealSubfield
#print axioms LPPQuarticRealSubfield.complexConjugate
#print axioms LPPQuarticRealSubfield.imageReal
#print axioms LPPQuarticRealSubfield.exactRealSubfield
