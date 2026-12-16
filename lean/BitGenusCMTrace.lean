module

public import BitGenusDelignePolarization

@[expose] public section

/-! The two coordinates of the CM type and the real trace on the
actual quartic order. All lattices use the same ordered pair of places. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open LPPWeilPairPlaces
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

namespace CM
variable (C : CMChoice R)
def emb (z : Roots p a b) : QuarticField p a b →ₐ[ℚ] ℂ :=
  C.embedding.comp (rootEmbed z)

theorem pi_apply (z : Roots p a b) : emb C z (pi p a b) = C.embedding z.val := by
  rw [emb,AlgHom.comp_apply,rootEmbedPi]

theorem inj : Function.Injective (emb C) := by
  intro x y e
  apply Subtype.ext
  apply C.embedding.injective
  exact (pi_apply C x).symm.trans ((DFunLike.congr_fun e _).trans (pi_apply C y))

theorem partner_apply (p0 : p ≠ 0) (z : Roots p a b) (x : QuarticField p a b) :
    emb C (partner p0 z) x = conj (emb C z x) := by
  have e : emb C (partner p0 z) = (emb C z).comp (quarticConj R.large R.box R.regular) := by
    apply AdjoinRoot.algHom_ext
    change emb C (partner p0 z) (pi p a b) = emb C z (quarticConj _ _ _ (pi p a b))
    rw [embedConj,pi_apply,pi_apply,partnerComplex R.large R.box]
  rw [e,AlgHom.comp_apply,embedConj]

theorem different : C.low ≠ C.high := by
  intro e
  have h := C.separate
  rw [e] at h
  exact lt_irrefl _ h

theorem other (p0 : p ≠ 0) : C.low ≠ partner p0 C.high := by
  intro e
  have h := C.separate
  rw [e,partnerComplex R.large R.box,Complex.conj_re] at h
  exact lt_irrefl _ h

theorem trace (x : QuarticField p a b) :
    (Algebra.trace ℚ (QuarticField p a b) x : ℝ) =
      2 * (emb C C.high x).re + 2 * (emb C C.low x).re := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let : Module.Finite ℚ (QuarticField p a b) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero).basis
  let eq := Equiv.ofBijective (emb C)
    ⟨inj C,fun f => factorsThrough R.large R.box R.regular C.embedding f⟩
  have trace_sum : algebraMap ℚ ℂ (Algebra.trace ℚ (QuarticField p a b) x) =
      ∑ f : QuarticField p a b →ₐ[ℚ] ℂ, f x := trace_eq_sum_embeddings ℂ
  have tr : algebraMap ℚ ℂ (Algebra.trace ℚ (QuarticField p a b) x) =
      ∑ z : Roots p a b, emb C z x :=
    trace_sum.trans (Fintype.sum_equiv eq (fun z => emb C z x) (fun f => f x) (fun _ => rfl)).symm
  have p0 : p ≠ 0 := by have := R.large; omega
  let m := partner (p := p) (a := a) (b := b) p0
  have all : (Finset.univ : Finset (Roots p a b)) = {C.high,m C.high,C.low,m C.low} := by
    ext z
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact rootExhaust R.large R.box R.regular p0 (different C) (other C p0) z
  have low : C.low ≠ m C.low := (partnerNe R.large R.box p0 _).symm
  have mid : m C.high ∉ ({C.low,m C.low} : Finset _) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨(other C p0).symm,fun e => different C ((partnerInvolutive p0).injective e.symm)⟩
  have hi : C.high ∉ ({m C.high,C.low,m C.low} : Finset _) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨(partnerNe R.large R.box p0 _).symm,(different C).symm,fun e => ?_⟩
    exact other C p0 ((congrArg m e).trans (partnerInvolutive p0 C.low)).symm
  rw [all,Finset.sum_insert hi,Finset.sum_insert mid,Finset.sum_insert (by simpa using low),
    Finset.sum_singleton] at tr
  change ((Algebra.trace ℚ (QuarticField p a b) x : ℚ) : ℂ) =
    emb C C.high x + (emb C (partner p0 C.high) x + (emb C C.low x + emb C (partner p0 C.low) x)) at tr
  rw [partner_apply,partner_apply] at tr
  have e := congrArg Complex.re tr
  simp only [Complex.ratCast_re,Complex.add_re,Complex.conj_re] at e
  exact e.trans (by ring)

def place (z : Roots p a b) : LPPIntegralClass.CM p a b →ₐ[ℚ] ℂ :=
  (emb C z).comp (quarticEquiv R.large R.box R.regular).symm.toAlgHom

theorem real_trace (x : LPPIntegralClass.CM p a b) :
    (Algebra.trace ℚ (LPPIntegralClass.CM p a b) x : ℝ) =
      2 * (place C C.high x).re + 2 * (place C C.low x).re := by
  rw [← Algebra.trace_eq_of_algEquiv (quarticEquiv R.large R.box R.regular).symm x]
  exact trace C _

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.real_trace
