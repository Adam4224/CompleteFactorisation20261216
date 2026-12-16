module

public import AuxiliaryRationalAddress
public import LateAuxiliaryRealizedMix
public import AcceptedCountTransfer
public import LateAuxiliaryBadField

@[expose] public section

/-! Astra 6.2. Transport the probability of excluding a fixed rational address
through the original mark likelihood and the actual setup conditioning. -/
noncomputable section
namespace AuxiliaryAddressTransport
open Finset Real FifthIncoming AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open FiniteExpectation OriginalFieldLaw LateAuxiliaryPhysicalLaw
open AuxiliaryPrintedNativeMoments (weight)
open scoped Classical

def failure {q : ℕ} (N p y j M V Q : ℕ) (t : ℕ×ZMod q) : Prop :=
  Q∣N ∨ ¬AuxiliaryRationalAddress.good p y j M V Q t

theorem prospective {q : ℕ} [NeZero q] (N p y j M V : ℕ) {b c d : ℝ}
    (modulus : avg q M (fun Q _=>LateAuxiliaryBadField.test N Q)≤b)
    (population : avg q M (AuxiliaryActualRationalLaw.failures q p y M V)≤c)
    (grid : avg q M (AuxiliaryRationalGridException.bad p y j M V)≤d) :
    avg q M (fun Q t=>if failure N p y j M V Q t then (1:ℝ) else 0)≤b+(c+d) := by
  let G:=fun Q (t : ℕ×ZMod q)=>if AuxiliaryRationalAddress.good p y j M V Q t then (0:ℝ) else 1
  have per (Q) (t : ℕ×ZMod q) : (if failure N p y j M V Q t then (1:ℝ) else 0)≤
      LateAuxiliaryBadField.test N Q+G Q t := by
    by_cases u:Q∣N <;> by_cases v:AuxiliaryRationalAddress.good p y j M V Q t <;>
      simp [failure,LateAuxiliaryBadField.test,G,u,v]
  have ge:=avgMono (q:=q) (M:=M) (fun Q _ t _=>AuxiliaryRationalAddress.indicator p y j M V Q t)
  rw [avgAdd] at ge
  have final:=avgMono (q:=q) (M:=M) (fun Q _ t _=>per Q t)
  rw [avgAdd] at final
  exact final.trans (add_le_add modulus (ge.trans (add_le_add population grid)))

theorem transport {N : ℕ} (T : LateAuxiliaryRationalTape.Setup N) (B : ℕ→(ℕ×ZMod T.q)→Prop) {δ : ℝ}
    (δ0 : 0≤δ)
    (measure : avg T.q T.height (fun Q t=>if B Q t then (1:ℝ) else 0)≤δ)
    (weightCap : ∀Q∈fieldPrimes T.height,∀t∈labels T.q T.height Q,weight N T.f Q t≤3)
    (mass : (1:ℝ)/8≤PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)) :
    ∀mp : 0<PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1),
      let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let A:=fun z : PhysicalRootedLaw.Tape×ZMod T.q=>setup T z.1
      let E:=fun z : PhysicalRootedLaw.Tape×ZMod T.q=>B z.1.1.1 (z.1.1.2,z.2)
      1/2≤J.prob A → J.prob E≤24*δ ∧ (conditioned J A).prob E≤48*δ := by
  intro mp J A E survive
  let I:=fun Q (t : ℕ×ZMod T.q)=>if B Q t then (1:ℝ) else 0
  have one : J.prob E≤24*δ := by
    change J.mean (LateAuxiliaryRealizedMix.label T I)≤_
    rw [LateAuxiliaryRealizedMix.meanLabel T mp]
    apply (div_le_iff₀ mp).mpr
    have h:=avgMono (q:=T.q) (M:=T.height) (f:=fun Q t=>weight N T.f Q t*I Q t) (g:=fun Q t=>3*I Q t)
      (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (weightCap Q hQ t ht) (by dsimp only [I];split <;> norm_num))
    rw [avgScale] at h
    have lift:=mul_le_mul_of_nonneg_left mass (mul_nonneg (by norm_num : (0:ℝ)≤24) δ0)
    exact h.trans ((mul_le_mul_of_nonneg_left measure (by norm_num)).trans ((by ring : 3*δ=(24*δ)*(1/8)).le.trans lift))
  have nonneg:=SameFieldMeasure.probNonneg (conditioned J A) E
  have lower:=mul_le_mul_of_nonneg_right survive nonneg
  have upper:=(AcceptedCountTransfer.restrict_test J A E).trans one
  exact ⟨one,by linarith only [lower,upper]⟩

end AuxiliaryAddressTransport
set_option linter.hashCommand false in
#print axioms AuxiliaryAddressTransport.transport
