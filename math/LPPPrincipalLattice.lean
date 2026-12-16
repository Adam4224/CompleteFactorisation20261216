module

public import LPPIntegralNormUnits

@[expose] public section

/-! Astra 6.2. The actual integral trace pairing in LPP II (8.3),
as a principal alternating isomorphism to the integral dual. -/
noncomputable section
namespace LPPPrincipalLattice
open Polynomial LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice LPPIntegralTrace
open LPPIntegralFrobenius LPPDeligneFrobenius LPPDeligneTraceForm LPPPolarizedInvolution
open LPPIntegralPolarization LPPIntegralClass LPPPolarizedTrace LPPQuarticRealSubfield
open scoped Polynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000
variable {p : ℕ} {a b : ℤ}

/-- Integral value of the explicit rational pairing. -/
def entry (large : 8100≤p) (box : InBox p a b) (I : Lattice p a b) (t s : I.ideal) : ℤ :=
  ((orientedIdealDual large box I.ideal I.beta I.real I.product (t:CM p a b)).mpr t.2
    (s:CM p a b) s.2).choose

theorem entry_eq (large : 8100≤p) (box : InBox p a b) (I : Lattice p a b) (t s : I.ideal) :
    (entry large box I t s:ℚ)=lambdaTrace (p:ℤ) a b I.beta (t:CM p a b) (s:CM p a b) :=
  ((orientedIdealDual large box I.ideal I.beta I.real I.product (t:CM p a b)).mpr t.2
    (s:CM p a b) s.2).choose_spec

theorem skew (large : 8100≤p) (box : InBox p a b) (I : Lattice p a b) (t s : I.ideal) :
    entry large box I t s = -entry large box I s t := by
  apply (show Function.Injective (fun n : ℤ => (n:ℚ)) from Int.cast_injective)
  change (entry large box I t s : ℚ)=((-entry large box I s t : ℤ):ℚ)
  rw [Int.cast_neg,entry_eq,entry_eq]
  exact LPPPolarizedInvolution.skew (p:ℤ) a b I.beta I.real (s:CM p a b) (t:CM p a b)

/-- The homomorphism attributed to a single entry of the source lattice. -/
def dualAt (large : 8100≤p) (box : InBox p a b) (I : Lattice p a b) (t : I.ideal) :
    I.ideal→ₗ[ℤ]ℤ where
  toFun := entry large box I t
  map_add' := by
    intro x y
    apply (show Function.Injective (fun n : ℤ => (n:ℚ)) from Int.cast_injective)
    change (entry large box I t (x+y):ℚ)=(entry large box I t x+entry large box I t y:ℤ)
    rw [Int.cast_add,entry_eq,entry_eq,entry_eq,←lambdaQExact,←lambdaQExact,←lambdaQExact]
    exact map_add _ _ _
  map_smul' := by
    intro n x
    apply (show Function.Injective (fun n : ℤ => (n:ℚ)) from Int.cast_injective)
    change (entry large box I t (n • x):ℚ)=((n*entry large box I t x:ℤ):ℚ)
    rw [Int.cast_mul,entry_eq,entry_eq,←lambdaQExact,←lambdaQExact]
    have r : ((n • x : I.ideal):CM p a b)=(n:ℚ) • (x:CM p a b) :=
      (algebraMap_smul ℚ n (x:CM p a b)).symm
    rw [r,map_smul]
    rfl

/-- The explicit homomorphism from the integral lattice to its dual. -/
def toDual (large : 8100≤p) (box : InBox p a b) (I : Lattice p a b) :
    I.ideal →ₗ[ℤ] (I.ideal→ₗ[ℤ]ℤ) where
  toFun := dualAt large box I
  map_add' := by
    intro x y
    ext z
    change entry large box I (x+y) z=entry large box I x z+entry large box I y z
    rw [skew large box I (x+y) z, skew large box I x z, skew large box I y z]
    change -(dualAt large box I z (x+y))=-(dualAt large box I z x)+ -(dualAt large box I z y)
    rw [map_add,neg_add]
  map_smul' := by
    intro n x
    ext z
    change entry large box I (n • x) z=n • entry large box I x z
    rw [skew large box I (n • x) z,skew large box I x z]
    change -(dualAt large box I z (n • x))=n • -(dualAt large box I z x)
    rw [map_smul,smul_neg]

theorem toDual_bijective (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Lattice p a b) : Function.Bijective (toDual large box I) := by
  constructor
  · intro t u eq
    obtain ⟨v,_hv,unique⟩ := integralPolarization large box r1 I.ideal I.beta I.real I.product
      (toDual large box I u)
    have tn : t=v := unique t fun s => (entry_eq large box I t s).symm.trans
      (congrArg (fun L : I.ideal→ₗ[ℤ]ℤ => (L s:ℚ)) eq)
    have un : u=v := unique u fun s => (entry_eq large box I u s).symm
    exact tn.trans un.symm
  · intro φ
    obtain ⟨t,ht,_⟩ := integralPolarization large box r1 I.ideal I.beta I.real I.product φ
    refine ⟨t,?_⟩
    ext s
    exact (show Function.Injective (fun n : ℤ => (n:ℚ)) from Int.cast_injective) ((entry_eq large box I t s).trans (ht s))

/-- The principal alternating isomorphism of the constructed integral
module, before invoking the geometric Deligne equivalence. -/
def principal (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Lattice p a b) : I.ideal≃ₗ[ℤ](I.ideal→ₗ[ℤ]ℤ) :=
  LinearEquiv.ofBijective _ (toDual_bijective large box r1 I)

theorem principal_eq (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Lattice p a b) (x y : I.ideal) :
    ((principal large box r1 I x y:ℤ):ℚ)=lambdaTrace (p:ℤ) a b I.beta (x:CM p a b) (y:CM p a b) :=
  entry_eq large box I x y

theorem principal_alternating (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Lattice p a b) (x : I.ideal) : principal large box r1 I x x=0 := by
  apply (show Function.Injective (fun n : ℤ => (n:ℚ)) from Int.cast_injective)
  change (principal large box r1 I x x : ℚ)=0
  rw [principal_eq]
  exact alternating (p:ℤ) a b I.beta I.real x

theorem principal_adjoint (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b) (x y : I.ideal) :
    principal large box r1 I (frobeniusI p a b I.ideal x) y =
      principal large box r1 I x (verschiebungI p a b I.ideal y) := by
  apply (show Function.Injective (fun n : ℤ => (n:ℚ)) from Int.cast_injective)
  change (principal large box r1 I (frobeniusI p a b I.ideal x) y : ℚ) =
    (principal large box r1 I x (verschiebungI p a b I.ideal y) : ℚ)
  rw [principal_eq,principal_eq]
  change lambdaTrace (p:ℤ) a b I.beta ((unitRoot (p:ℤ) a b) • (x:CM p a b)) y =
    lambdaTrace (p:ℤ) a b I.beta x ((conjugateRoot (p:ℤ) a b) • (y:CM p a b))
  rw [Algebra.smul_def,Algebra.smul_def]
  exact frobeniusAdjoint p a b I.beta x y

#print axioms principal
#print axioms principal_alternating
#print axioms principal_adjoint




/-- The same codifferent orientation used by the physical p-adic CM type. -/
def iota (p : ℕ) (a b : ℤ) : CM p a b :=
  includeInt (p:ℤ) a b (codifferentInverse (p:ℤ) a b)

theorem oriented_trace (large : 8100≤p) (box : InBox p a b) (I : Lattice p a b)
    (t s : CM p a b) :
    lambdaTrace (p:ℤ) a b I.beta t (iota p a b*s)=
      Algebra.trace ℚ (CM p a b) ((↑I.beta⁻¹:CM p a b)*s*conjugation (p:ℤ) a b t) := by
  have h : iota p a b*etaInv (p:ℤ) a b=1 :=
    etaInverse _ _ _ (positiveDenominator large box).ne'
  unfold lambdaTrace paired tracePair
  congr 1
  calc
    (↑I.beta⁻¹:CM p a b)*(iota p a b*s)*conjugation (p:ℤ) a b t*etaInv (p:ℤ) a b =
        (iota p a b*etaInv (p:ℤ) a b)*((↑I.beta⁻¹:CM p a b)*s*conjugation (p:ℤ) a b t) := by ring
    _ = _ := by rw [h,one_mul]

theorem oriented_symmetric (large : 8100≤p) (box : InBox p a b) (I : Lattice p a b)
    (t s : CM p a b) :
    lambdaTrace (p:ℤ) a b I.beta t (iota p a b*s)=
      lambdaTrace (p:ℤ) a b I.beta s (iota p a b*t) := by
  rw [oriented_trace large box,oriented_trace large box]
  let bar := conjugation (p:ℤ) a b
  have u : Units.map bar.toRingHom I.beta=I.beta := Units.ext I.real
  have inv : bar (↑I.beta⁻¹:CM p a b)=↑I.beta⁻¹ :=
    congrArg Units.val (congrArg Inv.inv u)
  rw [←traceConj (p:ℤ) a b ((↑I.beta⁻¹:CM p a b)*s*bar t)]
  change Algebra.trace ℚ (CM p a b) (bar ((↑I.beta⁻¹:CM p a b)*s*bar t))=_
  rw [map_mul bar,map_mul bar,inv,show bar (bar t)=t from conjugationInvolutive (p:ℤ) a b t]
  congr 1
  ring

theorem oriented_positive (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b)
    (positive : ∀ f : CM p a b →ₐ[ℚ] ℂ,0<(f (I.beta:CM p a b)).re)
    (x : CM p a b) (x0 : x≠0) :
    0<lambdaTrace (p:ℤ) a b I.beta x (iota p a b*x) := by
  let e := quarticEquiv large box r1
  let b' : (QuarticField p a b)ˣ := Units.map e.symm.toRingEquiv.toRingHom I.beta
  have x' : e.symm x≠0 := fun z => x0 (e.symm.injective (z.trans (map_zero e.symm).symm))
  have p' (f : QuarticField p a b →ₐ[ℚ] ℂ) : 0<(f (b':QuarticField p a b)).re :=
    positive (f.comp e.symm.toAlgHom)
  have pos := positiveNormTrace large box r1 b' (e.symm x) x' p'
  let t := (↑b'⁻¹ : QuarticField p a b)*e.symm x*quarticConj large box r1 (e.symm x)
  have eInv : e (↑b'⁻¹ : QuarticField p a b)=(↑I.beta⁻¹:CM p a b) :=
    e.apply_symm_apply _
  have z : e t=(↑I.beta⁻¹:CM p a b)*x*conjugation (p:ℤ) a b x := by
    simp [t,eInv,quarticConj,e]
  have trace := Algebra.trace_eq_of_algEquiv e t
  rw [z] at trace
  rw [oriented_trace large box,trace]
  exact pos

#print axioms oriented_trace
#print axioms oriented_symmetric
#print axioms oriented_positive
end LPPPrincipalLattice
