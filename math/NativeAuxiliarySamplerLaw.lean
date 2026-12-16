module

public import NativeAuxiliaryAcceptedCount

@[expose] public section

/-! Astra 6.2. The normalized auxiliary measure is the actual conditional
law of uniform denominator, offset and residue with the bounded tape.
For an unmarked request the single residue leaves the tape unrestricted. -/
noncomputable section
namespace NativeAuxiliarySamplerLaw

open Finset Real FiniteExpectation OriginalFieldLaw FifthIncoming
open AuxiliaryTaggedEnergy AuxiliaryOriginalMoment NativeAuxiliaryAcceptedMeasure NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedCount PhysicalAuxiliaryCountLaw PhysicalFiniteSampler OriginalFiniteCoefficientLaw
open AuxiliaryPrintedScales
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (weight hits)
open scoped Classical BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000

variable {n q M N : ℕ} [NeZero q]

def rawAddresses (q M : ℕ) [NeZero q] : Finset (Address q) :=
  (fieldPrimes M).sigma fun _=>(offsets M) ×ˢ (univ : Finset (ZMod q))

theorem rawCard : ((rawAddresses q M).card:ℝ)=envSize M*q := by
  rw [rawAddresses,card_sigma]
  simp [card_product,card_univ,ZMod.card,sum_const,envSize,mul_assoc,mul_comm,mul_left_comm]

theorem eligibleSubset : addresses q M⊆rawAddresses q M := fun x hx=>by
  obtain ⟨b,h⟩ := addresses_mem x |>.mp hx
  exact mem_sigma.mpr ⟨b,(mem_filter.mp h).1⟩

def uniformAddresses (env : 0<envSize M) : Law (Address q) :=
  Law.normalized (rawAddresses q M) (fun _=>1) (fun _ _=>zero_le_one) (by
    simp only [sum_const,nsmul_eq_mul,mul_one,rawCard]
    exact mul_pos env (Nat.cast_pos.mpr (NeZero.pos q)))

theorem uniformMean (env : 0<envSize M) (F : Address q→ℝ) :
    (uniformAddresses env).mean F=(∑z∈rawAddresses q M,F z)/(envSize M*q) := by
  unfold uniformAddresses
  rw [Law.uniform_tape]
  · rw [rawCard]
  · apply card_pos.mp
    have h : (0:ℝ)<(rawAddresses q M).card := by
      rw [rawCard]
      exact mul_pos env (Nat.cast_pos.mpr (NeZero.pos q))
    exact Nat.cast_pos.mp h

def coeff (n N : ℕ) (jp : 0<N.size) : Law Word :=
  vectors (noise N) N.size (Nat.pow_pos (by decide)) jp (n+2)

def rootTest (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Address q) (xs : Word) : Prop :=
  q=1 ∨ accepts id (FifthChildRootLaw.event (Q:=z.1) (r:=z.2.1) (f z.1 z.2.1) z.2.2) xs

def restriction (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Address q) (xs : Word) : Prop :=
  z∈addresses q M ∧ rootTest f z xs

theorem probRoot (jp : 0<N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Address q) :
    (q:ℝ)*(coeff n N jp).prob (rootTest f z)=weight N f z.1 z.2 := by
  by_cases one : q=1
  · have ev : rootTest f z = fun _=>True := by funext x;exact propext (iff_true_intro (Or.inl one))
    rw [ev,Law.prob]
    simp only [if_true,Law.mean_const,weight,mass,if_pos one]
  · have ev : rootTest f z=accepts id (FifthChildRootLaw.event (Q:=z.1) (r:=z.2.1) (f z.1 z.2.1) z.2.2) := by
      funext x; simp only [rootTest,one,false_or]
    rw [ev,weight,mass,if_neg one]
    congr 1
    exact PhysicalMarkedGuardMeasure.mass _ _ _ _ _

private theorem lawExt {X : Type*} {P Q : Law X}
    (support : P.support=Q.support) (weight : P.weight=Q.weight) : P=Q := by
  cases P;cases Q;cases support;cases weight;rfl

theorem conditionedRoot (jp : 0<N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Address q) :
    conditioned (coeff n N jp) (rootTest f z)=tape (Q:=z.1) (r:=z.2.1) N jp (f z.1 z.2.1) z.2.2 := by
  by_cases one : q=1
  · have ev : rootTest f z=fun _=>True := by funext x;exact propext (iff_true_intro (Or.inl one))
    rw [tape,if_pos one]
    change conditioned (coeff n N jp) (rootTest f z)=coeff n N jp
    rw [ev,conditioned]
    have full : (coeff n N jp).prob (fun _=>True)=1 := by simp [Law.prob,Law.mean_const]
    rw [dif_pos (full ▸ zero_lt_one)]
    apply lawExt
    · simp [Law.normalized]
    · funext x
      simp [Law.normalized,Law.total]
  · have ev : rootTest f z=accepts id (FifthChildRootLaw.event (Q:=z.1) (r:=z.2.1) (f z.1 z.2.1) z.2.2) := by
      funext x; simp only [rootTest,one,false_or]
    rw [tape,if_neg one,ev]
    rfl

theorem conditionalFibre (jp : 0<N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Address q)
    (hz : z∈addresses q M) :
    conditioned (coeff n N jp) (restriction (M:=M) f z)=tape (Q:=z.1) (r:=z.2.1) N jp (f z.1 z.2.1) z.2.2 := by
  have ev : restriction (M:=M) f z=rootTest f z := by funext x; simp only [restriction,hz,true_and]
  rw [ev,conditionedRoot]

theorem densityActual (jp : 0<N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Address q) :
    density (q:ℝ) (fun _ : Address q=>coeff n N jp) (restriction (M:=M) f) z=
      if z∈addresses q M then weight N f z.1 z.2 else 0 := by
  unfold density
  by_cases hz : z∈addresses q M
  · have ev : restriction (M:=M) f z=rootTest f z := by funext x; simp only [restriction,hz,true_and]
    rw [ev,if_pos hz,probRoot]
  · have ev : restriction (M:=M) f z=fun _=>False := by funext x;simp only [restriction,hz,false_and]
    rw [ev,if_neg hz]
    simp only [Law.prob,if_false,Law.mean_const,mul_zero]

private theorem cutSum (F : Address q→ℝ) :
    (∑z∈rawAddresses q M,if z∈addresses q M then F z else 0) = ∑z∈addresses q M,F z := by
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr eligibleSubset]

theorem physical (jp : 0<N.size) (R : AuxiliaryPrintedProfile.Row) (p : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) {e : ℕ} (o : PhysicalPointTest.Request e)
    [NeZero N] (env : 0<envSize (height AuxiliaryPrintedProfile.d N))
    (wp : 0<avg q (height AuxiliaryPrintedProfile.d N) (weight N f))
    (w0 : ∀Q∈fieldPrimes (height AuxiliaryPrintedProfile.d N),∀t∈labels q (height AuxiliaryPrintedProfile.d N) Q,
      0≤weight N f Q t) (F : Joint (q:=q) Word→ℝ) :
    let E := machine (q:=q) jp R p f o env wp w0
    let I := height AuxiliaryPrintedProfile.d N
    (marked (uniformAddresses (q:=q) env) (fun _=>coeff n N jp) (restriction (M:=I) f)).mean F=
      (original E).mean F := by
  intro E I
  let a := uniformAddresses (q:=q) env
  let c := fun _ : Address q=>coeff n N jp
  let R₀ := restriction (q:=q) (M:=I) f
  have dm : a.mean (density (q:ℝ) c R₀)=avg q I (weight N f) := by
    rw [uniformMean (q:=q) (M:=I)]
    simp_rw [show ∀ z : Address q,density (q:ℝ) c R₀ z=if z∈addresses q I then weight N f z.1 z.2 else 0 from
      densityActual (q:=q) (M:=I) jp f]
    rw [cutSum,addresses_sum]
    rfl
  rw [originalMomentFormula a c R₀ (q:ℝ) (dm.symm ▸ wp),dm,meanFormula,uniformMean (q:=q) (M:=I)]
  congr 1
  have pointwise (z : Address q) :
      density (q:ℝ) c R₀ z*(conditioned (c z) (R₀ z)).mean (fun x=>F ⟨z,x⟩)=
        if z∈addresses q I then weight N f z.1 z.2*(E.localLaw z).mean (fun x=>F ⟨z,x⟩) else 0 := by
    rw [show density (q:ℝ) c R₀ z=_ from densityActual (M:=I) jp f z]
    by_cases hz : z∈addresses q I
    · rw [if_pos hz,if_pos hz,show conditioned (c z) (R₀ z)=E.localLaw z from conditionalFibre (M:=I) jp f z hz]
    · simp only [if_neg hz,zero_mul]
  simp_rw [pointwise]
  rw [cutSum,addresses_sum]
  rfl

theorem accepted (jp : 0<N.size) (R : AuxiliaryPrintedProfile.Row) (p : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) {e : ℕ} (o : PhysicalPointTest.Request e)
    [NeZero N] (env : 0<envSize (height AuxiliaryPrintedProfile.d N))
    (wp : 0<avg q (height AuxiliaryPrintedProfile.d N) (weight N f))
    (w0 : ∀Q∈fieldPrimes (height AuxiliaryPrintedProfile.d N),∀t∈labels q (height AuxiliaryPrintedProfile.d N) Q,
      0≤weight N f Q t) (F : Joint (q:=q) Word→ℝ)
    (pos : 0<fraction (machine (q:=q) jp R p f o env wp w0)) :
    let E := machine (q:=q) jp R p f o env wp w0
    let I := height AuxiliaryPrintedProfile.d N
    let P := marked (uniformAddresses (q:=q) env) (fun _=>coeff n N jp) (restriction (M:=I) f)
    (conditioned P (guard E)).mean F=(law E).mean F := by
  intro E I P
  have eqProbability : P.prob (guard E)=fraction E :=
    physical jp R p f o env wp w0 (fun x=>if guard E x then 1 else 0)
  have eqMoment : P.mean (keep (guard E) F)=(original E).mean (keep (guard E) F) :=
    physical jp R p f o env wp w0 (keep (guard E) F)
  have h := conditionalIntegral P (guard E) F
  have h' := conditionalIntegral (original E) (guard E) F
  rw [eqProbability,eqMoment] at h
  exact mul_left_cancel₀ pos.ne' (h.trans h'.symm)

end NativeAuxiliarySamplerLaw
