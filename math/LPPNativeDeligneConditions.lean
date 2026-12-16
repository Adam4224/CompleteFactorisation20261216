module

public import LPPNativeDeligne

@[expose] public section

/-! Astra 6.2. The native Picard representative satisfies all listed
algebraic conditions of a principally polarized ordinary Deligne
module before the external geometric equivalence is applied. -/
noncomputable section
namespace LPPNativeDeligneConditions
open LPPActualPicard LPPNativeDeligne LPPIntegralClass LPPPrincipalLattice
open LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing LPPWeilGaloisQuartic
open LPPPhysicalCMValuation LPPPositiveCMPlace LPPPositiveCMType LPPWeilPairPlaces
open LPPQuarticRealSubfield LPPDeligneTraceForm LPPDeligneFrobenius
open IsDedekindDomain Polynomial
open scoped Polynomial NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} {a b : ℤ}

def unitRoots (v : HeightOneSpectrum (𝓞 (Splitting p a b))) : Finset (Roots p a b) :=
  Finset.univ.filter (fun z=>v.valuation (Splitting p a b) (z:Splitting p a b)=1)

def orientedValue (R : Regular p a b)
    (embedding : Splitting p a b →ₐ[ℚ] ℂ) (z : Roots p a b) : ℝ :=
  (embedding (rootEmbed (p := p) (a := a) (b := b) z
    (eta (p := p) (a := a) (b := b) R.large R.box R.regular))).im

def primeBelowOne (place : HeightOneSpectrum (𝓞 (Splitting p a b))) : Prop :=
  ∀ n : ℤ, place.valuation (Splitting p a b) (n : Splitting p a b) < 1 ↔ (p : ℤ) ∣ n

def rootBelowOne (place : HeightOneSpectrum (𝓞 (Splitting p a b)))
    (z : Roots p a b) : Prop :=
  place.valuation (Splitting p a b) z.val < 1

attribute [local irreducible] LPPWeilBox.weilPolynomial in
structure CMChoice {p : ℕ} {a b : ℤ} (R : Regular p a b) where
  embedding : Splitting p a b→ₐ[ℚ]ℂ
  place : HeightOneSpectrum (𝓞 (Splitting p a b))
  high : Roots p a b
  low : Roots p a b
  map_p : primeBelowOne (p := p) (a := a) (b := b) place
  high_small : rootBelowOne (p := p) (a := a) (b := b) place high
  low_small : rootBelowOne (p := p) (a := a) (b := b) place low
  high_oriented : 0 < orientedValue (p := p) (a := a) (b := b) R embedding high
  low_oriented : 0 < orientedValue (p := p) (a := a) (b := b) R embedding low
  separate : (embedding low.val).re < (embedding high.val).re
  unit_count : (unitRoots (p := p) (a := a) (b := b) place).card = 2

theorem actualCMChoice (R : Regular p a b) (reg2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (prime : p.Prime) (ordinary : ¬(p:ℤ)∣b) : Nonempty (CMChoice R) := by
  classical
  obtain ⟨f,x,y,v,vp,vx,vy,vxb,vyb,fx,fy,xy⟩ :=
    positiveCMValuation R.large R.box R.regular reg2 prime ordinary
  have ynx : y≠x := by
    intro e
    rw [e] at xy
    exact (lt_irrefl _ xy)
  have ynb : y≠partner prime.ne_zero x := by
    intro e
    have vb := congrArg (fun z : Roots p a b=>v.valuation (Splitting p a b) (z:Splitting p a b)) e
    change v.valuation (Splitting p a b) (y:Splitting p a b)=v.valuation (Splitting p a b) (partner prime.ne_zero x:Splitting p a b) at vb
    rw [vxb] at vb
    exact (ne_of_lt vy) vb
  refine ⟨⟨f,v,x,y,vp,vx,vy,fx,fy,xy,?_⟩⟩
  have all : unitRoots (p := p) (a := a) (b := b) v={partner prime.ne_zero x,partner prime.ne_zero y} := by
    ext z
    simp only [unitRoots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      rcases rootExhaust R.large R.box R.regular prime.ne_zero ynx ynb z with e|e|e|e
      · rw [e] at h
        exact ((ne_of_lt vx) h).elim
      · exact Or.inl e
      · rw [e] at h
        exact ((ne_of_lt vy) h).elim
      · exact Or.inr e
    · rintro (rfl|rfl)
      · exact vxb
      · exact vyb
  rw [all,Finset.card_insert_of_notMem,Finset.card_singleton]
  simp only [Finset.mem_singleton]
  exact fun e=>ynx ((partnerInvolutive (a:=a) (b:=b) prime.ne_zero).injective e).symm

instance rationalCMFinite (p : ℕ) (a b : ℤ) : Module.Finite ℚ (CM p a b) :=
  Module.Finite.of_basis (LPPTraceDualLattice.rationalBasis (p:ℤ) a b)

structure Verified (R : Regular p a b) (I : Pairs p a b) : Prop where
  charpoly : (integerMatrix R I).charpoly=weilPolynomial p a b
  semisimple : (multiplication p a b).IsSemisimple
  weil : ∀ z : ℂ,(weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z=0 →
    Complex.normSq z=(p:ℝ)
  fv : ∀t : I.1.ideal,
    frobeniusI p a b I.1.ideal (verschiebungI p a b I.1.ideal t)=(p:ℤ) • t
  alternating : ∀t : I.1.ideal,principal R.large R.box R.regular I.1 t t=0
  adjoint : ∀t s : I.1.ideal,principal R.large R.box R.regular I.1
    (frobeniusI p a b I.1.ideal t) s=
    principal R.large R.box R.regular I.1 t (verschiebungI p a b I.1.ideal s)
  symmetric : ∀t s : CM p a b,lambdaTrace (p:ℤ) a b I.1.beta t (iota p a b*s)=
    lambdaTrace (p:ℤ) a b I.1.beta s (iota p a b*t)
  positive : ∀t : CM p a b,t≠0 →
    0<lambdaTrace (p:ℤ) a b I.1.beta t (iota p a b*t)
  cm_choice : Nonempty (CMChoice R)
  simple_powers : ∀n : ℕ,0<n → Irreducible (((multiplication p a b)^n).charpoly)

theorem actual (R : Regular p a b) (I : Pairs p a b) (reg2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (prime : p.Prime) (ordinary : ¬(p:ℤ)∣b) : Verified R I := by
  have semi : (multiplication p a b).IsSemisimple := by
    have irreducible := LPPWeilIrreducible.actual R.large R.box R.regular
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero irreducible.squarefree
    rw [multiplication,aeval_algHom_apply,rationalRootEquation,map_zero]
  have roots (z : ℂ) (hz : (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z=0) :
      Complex.normSq z=(p:ℝ) := LPPWeilOrderChoice.complexRootNorm R.large R.box hz
  have powers (n : ℕ) (positive : 0<n) : Irreducible (((multiplication p a b)^n).charpoly) := by
    let e := quarticEquiv R.large R.box R.regular
    have m : e.toLinearEquiv.conj ((frobeniusQ p a b)^n)=(multiplication p a b)^n := by
      calc
        _ = (e.toLinearEquiv.conj (frobeniusQ p a b))^n :=
          map_pow e.toLinearEquiv.conjRingEquiv (frobeniusQ p a b) n
        _ = _ := congrArg (fun T : Module.End ℚ (CM p a b) => T^n) (mult_conj R)
    rw [←m, LinearEquiv.charpoly_conj]
    exact (powerCharpoly R.large R.box R.regular reg2 prime ordinary positive).2
  exact ⟨integral_charpoly R I,semi,roots,
    fun t=>(frobeniusVerschiebung p a b I.1.ideal t).1,
    principal_alternating R.large R.box R.regular I.1,principal_adjoint R.large R.box R.regular I.1,
    oriented_symmetric R.large R.box I.1,oriented_positive R.large R.box R.regular I.1 I.2,
    actualCMChoice R reg2 prime ordinary,powers⟩

end LPPNativeDeligneConditions

set_option linter.hashCommand false in
#print axioms LPPNativeDeligneConditions.actual
