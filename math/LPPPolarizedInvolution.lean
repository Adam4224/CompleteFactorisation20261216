module

public import LPPPolarizedTrace
public import LPPIntegralFrobenius

@[expose] public section

/-! Astra 6.2. The alternating form on the actual localized order
and its perfect integral restriction from LPP II Proposition 8.2. -/
noncomputable section
namespace LPPPolarizedInvolution
open Polynomial LPPIntegralTrace LPPQuadraticOrder LPPIntegralFrobenius
open LPPTraceDualLattice LPPPolarizedTrace
open scoped Polynomial nonZeroDivisors Pointwise
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 800000

theorem conjugateQuadratic (p a b : ℤ) :
    aeval (conjugateRoot p a b) (equation (gen a b) (zMap a b p))=0 := by
  let R := FullOrder p a b
  let m := rMap p a b
  let P := zMap a b p
  have root := rootProduct p a b
  rw [IsScalarTower.algebraMap_apply ℤ (RealOrder a b) R p] at root
  simp only [equation,map_pow,map_add,map_sub,map_mul,aeval_X,aeval_C]
  change conjugateRoot p a b^2-m (gen a b)*conjugateRoot p a b+m P=0
  rw [←rootSum]
  linear_combination -root

def integralConj (p a b : ℤ) : FullOrder p a b →ₐ[RealOrder a b] FullOrder p a b :=
  AdjoinRoot.liftAlgHom (equation (gen a b) (zMap a b p))
    (Algebra.ofId (RealOrder a b) (FullOrder p a b)) (conjugateRoot p a b)
    (conjugateQuadratic p a b)

theorem integralConjRoot (p a b : ℤ) :
    integralConj p a b (unitRoot p a b)=conjugateRoot p a b :=
  AdjoinRoot.liftAlgHom_root (equation (gen a b) (zMap a b p)) _ _ (conjugateQuadratic p a b)

theorem integralConjOther (p a b : ℤ) :
    integralConj p a b (conjugateRoot p a b)=unitRoot p a b := by
  conv_lhs => rw [conjugateRoot,map_sub,AlgHom.commutes,integralConjRoot]
  rw [conjugateRoot,sub_sub_cancel]

theorem integralInvolutive (p a b : ℤ) : Function.Involutive (integralConj p a b) := by
  have eq : (integralConj p a b).comp (integralConj p a b)=
      AlgHom.id (RealOrder a b) (FullOrder p a b) := by
    apply AdjoinRoot.algHom_ext
    change integralConj p a b (integralConj p a b (unitRoot p a b))=unitRoot p a b
    rw [integralConjRoot,integralConjOther]
  intro x
  exact DFunLike.congr_fun eq x

theorem fixesIntegralScalars (p a b n : ℤ) :
    integralConj p a b (algebraMap ℤ (FullOrder p a b) n)=
      algebraMap ℤ (FullOrder p a b) n := map_intCast _ _

def liftConj (p a b : ℤ) : RationalOrder p a b→+*RationalOrder p a b := by
  let M := Algebra.algebraMapSubmonoid (FullOrder p a b) ℤ⁰
  let f := (integralConj p a b).toRingHom
  have preserved : M≤M.comap f := by
    intro x hx
    change x∈(nonZeroDivisors ℤ).map (algebraMap ℤ (FullOrder p a b)) at hx
    obtain ⟨r,hr,rfl⟩ := hx
    change integralConj p a b (algebraMap ℤ (FullOrder p a b) r)∈M
    rw [fixesIntegralScalars]
    exact ⟨r,hr,rfl⟩
  exact IsLocalization.map (RationalOrder p a b) f preserved

def conjugation (p a b : ℤ) : RationalOrder p a b→ₐ[ℚ]RationalOrder p a b where
  toRingHom := liftConj p a b
  commutes' r := by
    have eq : (liftConj p a b).comp (algebraMap ℚ (RationalOrder p a b)) =
        algebraMap ℚ (RationalOrder p a b) := Subsingleton.elim _ _
    exact DFunLike.congr_fun eq r

theorem conjugationInt (p a b : ℤ) (x : FullOrder p a b) :
    conjugation p a b (includeInt p a b x) = includeInt p a b (integralConj p a b x) := by
  change liftConj p a b (includeInt p a b x)=_
  unfold liftConj
  exact IsLocalization.map_eq (M:=Algebra.algebraMapSubmonoid (FullOrder p a b) ℤ⁰) _ _

theorem conjugationInvolutive (p a b : ℤ) : Function.Involutive (conjugation p a b) := by
  let K := RationalOrder p a b
  let R := FullOrder p a b
  let g := (conjugation p a b).toRingHom
  let m := Algebra.algebraMapSubmonoid R ℤ⁰
  have e :
      ((g.comp g).comp (includeInt p a b))=(RingHom.id K).comp (includeInt p a b) := by
    apply RingHom.ext
    intro r
    change conjugation p a b (conjugation p a b (includeInt p a b r))=includeInt p a b r
    simp only [conjugationInt,integralInvolutive p a b r]
  have h := IsLocalization.ringHom_ext m e
  intro x
  exact DFunLike.congr_fun h x

def conjugationEquiv (p a b : ℤ) : RationalOrder p a b≃ₐ[ℚ]RationalOrder p a b :=
  AlgEquiv.ofBijective (conjugation p a b)
    ⟨(conjugationInvolutive p a b).injective,(conjugationInvolutive p a b).surjective⟩

theorem traceConj (p a b : ℤ) (x : RationalOrder p a b) :
    Algebra.trace ℚ (RationalOrder p a b) (conjugation p a b x)=
      Algebra.trace ℚ (RationalOrder p a b) x :=
  Algebra.trace_eq_of_algEquiv (conjugationEquiv p a b) x

private theorem gapConj (p a b : ℤ) :
    integralConj p a b (gap (gen a b) (zMap a b p))= -gap (gen a b) (zMap a b p) := by
  change integralConj p a b (2*unitRoot p a b-rMap p a b (gen a b))=
    -(2*unitRoot p a b-rMap p a b (gen a b))
  rw [map_sub,map_mul,map_ofNat,integralConjRoot,AlgHom.commutes,conjugateRoot]
  ring

theorem etaInvConj (p a b : ℤ) :
    conjugation p a b (etaInv p a b)= -etaInv p a b := by
  simp only [etaInv,map_mul,AlgHom.commutes,conjugationInt,dualNumerator,codifferentInverse,
    gapConj,map_neg,mul_neg]

def paired (p a b : ℤ) (beta : (RationalOrder p a b)ˣ)
    (x y : RationalOrder p a b) : ℚ :=
  tracePair p a b beta x (conjugation p a b y)

theorem skew (p a b : ℤ) (beta : (RationalOrder p a b)ˣ)
    (real : conjugation p a b (beta:RationalOrder p a b)=beta)
    (x y : RationalOrder p a b) : paired p a b beta x y= -paired p a b beta y x := by
  let K := RationalOrder p a b
  let e := conjugation p a b
  let b' : K := (↑beta⁻¹)
  have inv : e b'=b' := by
    have eq0 : (beta:K)*b'=1 := beta.mul_inv
    have eq1 := congrArg e eq0
    change e (↑beta*b')=e 1 at eq1
    rw [map_mul,map_one] at eq1
    change e (beta:K)=beta at real
    rw [real] at eq1
    calc
      _ = b' * ((beta:K)*e b') := by rw [←mul_assoc,beta.inv_mul,one_mul]
      _ = _ := by rw [eq1,mul_one]
  let r := b'*x*e y*etaInv p a b
  have img : e r= -(b'*y*e x*etaInv p a b) := by
    simp only [r,map_mul,inv,e,etaInvConj,mul_neg]
    rw [conjugationInvolutive p a b y]
    ring
  change Algebra.trace ℚ K r= -Algebra.trace ℚ K (b'*y*e x*etaInv p a b)
  rw [←traceConj p a b r]
  change Algebra.trace ℚ K (e r)=_
  rw [img,map_neg]

theorem alternating (p a b : ℤ) (beta : (RationalOrder p a b)ˣ)
    (real : conjugation p a b (beta:RationalOrder p a b)=beta)
    (x : RationalOrder p a b) : paired p a b beta x x=0 := by
  have h := skew p a b beta real x x
  linarith only [h]

def conjugateLattice (p a b : ℤ) (I : Submodule (FullOrder p a b) (RationalOrder p a b)) :
    Submodule (FullOrder p a b) (RationalOrder p a b) where
  carrier := {x | conjugation p a b x∈I}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change conjugation p a b (x+y)∈I
    rw [map_add]
    exact I.add_mem hx hy
  smul_mem' := by
    intro r x hx
    change conjugation p a b (r • x)∈I
    rw [Algebra.smul_def,map_mul,conjugationInt,←Algebra.smul_def]
    exact I.smul_mem (integralConj p a b r) hx

theorem memConjugate (p a b : ℤ) (I : Submodule (FullOrder p a b) (RationalOrder p a b))
    (x : RationalOrder p a b) :
    x∈conjugateLattice p a b I ↔ conjugation p a b x∈I := Iff.rfl

theorem pairedIdealDual {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : LPPWeilBox.InBox p a b)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b))
    (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (product : I*conjugateLattice (p:ℤ) a b I=
      Submodule.span (FullOrder (p:ℤ) a b) ({(beta:RationalOrder (p:ℤ) a b)}:Set _))
    (x : RationalOrder (p:ℤ) a b) :
    (∀y∈I,integral (paired (p:ℤ) a b beta x y)) ↔ x∈I := by
  have dual := actualIdealDual large box I (conjugateLattice (p:ℤ) a b I) beta product x
  rw [←dual]
  constructor
  · intro h y hy
    have h1 := h (conjugation (p:ℤ) a b y) ((memConjugate _ _ _ _ _).mp hy)
    simpa only [paired,conjugationInvolutive (p:ℤ) a b y] using h1
  · intro h y hy
    apply h
    exact (memConjugate _ _ _ _ _).mpr (by simpa only [conjugationInvolutive (p:ℤ) a b y] using hy)

end LPPPolarizedInvolution
#print axioms LPPPolarizedInvolution.skew
#print axioms LPPPolarizedInvolution.alternating
#print axioms LPPPolarizedInvolution.pairedIdealDual
