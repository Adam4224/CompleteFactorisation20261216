module

public import NativeLateMainFibre
public import FiniteRealizedMixture

@[expose] public section

/-! Astra 6.2. Reindex each original main root mark as a prospective
rational address and the original Option coefficient word. -/
noncomputable section
namespace NativeLateMainMixtureLaw
open Finset Real IntegerInputScales FifthIncoming
open NativeLateMainSchedule (sigma)
open NativeLateMainRootTape (sigmaPos originalSampler)
open FifthIncomingPublic (markedMean)
open OriginalFieldLaw FiniteExpectation OriginalFiniteCoefficientLaw PhysicalFiniteSampler
open OriginalSignedRootTape (finiteMass)
open scoped Classical BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 17000
set_option linter.hashCommand false

abbrev Address (q : ℕ) := (ℕ×ℕ)×ZMod q
abbrev Word := List (Option ℤ)

def labels (q M : ℕ) [NeZero q] : Finset (Address q) :=
  (fieldPrimes M ×ˢ offsets M) ×ˢ univ

theorem labelsCard (q M : ℕ) [NeZero q] : ((labels q M).card:ℝ)=envSize M*(q:ℝ) := by
  simp only [labels,card_product,card_univ,ZMod.card,Nat.cast_mul,envSize]

def prospective (q M : ℕ) [NeZero q] (env : 0<envSize M) : Law (Address q) :=
  Law.normalized (labels q M) (fun _=>1) (fun _ _=>zero_le_one)
    (by simp only [sum_const,nsmul_eq_mul,mul_one,labelsCard]
        exact mul_pos env (Nat.cast_pos.mpr (NeZero.pos q)))

theorem addressSupport {q M : ℕ} [NeZero q] {env : 0<envSize M} {a : Address q}
    (h : a∈(prospective q M env).support) : a.1.1∈fieldPrimes M ∧ a.1.2∈offsets M := by
  exact mem_product.mp (mem_product.mp h).1

theorem average {q M : ℕ} [NeZero q] (env : 0<envSize M) (F : Address q→ℝ) :
    (prospective q M env).mean F=
      originalMean M (fun Q r=>∑t : ZMod q,F ((Q,r),t))/(q:ℝ) := by
  change (∑a∈labels q M,(1/(∑_x∈labels q M,1:ℝ))*F a)=_
  simp only [sum_const,nsmul_eq_mul,mul_one,labelsCard,one_div,inv_mul_eq_div,←sum_div]
  rw [labels,sum_product,sum_product]
  simp only [originalMean,div_div]

def coefficients (k N d : ℕ) (large : 64≤N.size) : Law Word :=
  vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) d

def selected {n q : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : Address q) (xs : Word) : Prop :=
  admissible q a.1.1 a.1.2 a.2 ∧
    accepts id (FifthChildRootLaw.event (Q:=a.1.1) (r:=a.1.2) (f a.1.1 a.1.2) a.2) xs

def read {q : ℕ} (F : ℕ→ℕ→ZMod q→Word→ℝ) (z : Tape (Address q) Word) : ℝ :=
  F z.1.1.1 z.1.1.2 z.1.2 z.2

def reorder {q : ℕ} (z : Tape (Address q) Word) : PhysicalRootedLaw.Tape×ZMod q :=
  (⟨z.1.1,z.2⟩,z.1.2)

theorem fibre {n q k N : ℕ} (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) {a : Address q} (ad : admissible q a.1.1 a.1.2 a.2) :
    conditioned (coefficients k N (n+2) large) (selected f a)=
      NativeLateMainFibre.original k N a.1.1 a.1.2 large (f a.1.1 a.1.2) a.2 := by
  unfold NativeLateMainFibre.original coefficients
  congr 1
  funext xs
  apply propext
  exact and_iff_right ad

theorem likelihood {n q k N : ℕ} (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : Address q) :
    density (q:ℝ) (fun _=>coefficients k N (n+2) large) (selected f) a=
      if admissible q a.1.1 a.1.2 a.2 then
        (q:ℝ)*finiteMass N.size (sigma k N)
          (FifthChildRootLaw.event (Q:=a.1.1) (r:=a.1.2) (f a.1.1 a.1.2) a.2) else 0 := by
  unfold density
  by_cases ad : admissible q a.1.1 a.1.2 a.2
  · rw [if_pos ad]
    have eq : selected f a=accepts id (FifthChildRootLaw.event (Q:=a.1.1) (r:=a.1.2) (f a.1.1 a.1.2) a.2) := by
      funext xs
      exact propext (and_iff_right ad)
    rw [eq]
    exact congrArg ((q:ℝ)*·) (PhysicalMarkedGuardMeasure.mass _ _ _ _ _)
  · rw [if_neg ad]
    have z : (coefficients k N (n+2) large).prob (selected f a)=0 := by
      change (coefficients k N (n+2) large).mean (fun xs=>if selected f a xs then 1 else 0)=0
      simp only [selected,ad,false_and,if_false,Law.mean_const]
    rw [z,mul_zero]

theorem numerator {n q k N M : ℕ} [Fact q.Prime] (large : 64≤N.size) (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→Word→ℝ) :
    let p := prospective q M env
    let c := fun _=>coefficients k N (n+2) large
    p.mean (fun a=>density (q:ℝ) c (selected f) a*
      (conditioned (c a) (selected f a)).mean (fun xs=>F a.1.1 a.1.2 a.2 xs))=
      markedMean (originalSampler k N large) M f F := by
  intro p c
  let μ := fun Q r (s : ZMod q)=>finiteMass N.size (sigma k N)
    (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s)
  let G := fun Q r (s : ZMod q)=>(NativeLateMainFibre.original k N Q r large (f Q r) s).mean (F Q r s)
  have point (a : Address q) :
      density (q:ℝ) c (selected f) a*
        (conditioned (c a) (selected f a)).mean (fun xs=>F a.1.1 a.1.2 a.2 xs) =
      (q:ℝ)*(if admissible q a.1.1 a.1.2 a.2 then μ a.1.1 a.1.2 a.2*G a.1.1 a.1.2 a.2 else 0) := by
    change density (q:ℝ) (fun _=>coefficients k N (n+2) large) (selected f) a*_ = _
    rw [likelihood]
    by_cases ad : admissible q a.1.1 a.1.2 a.2
    · rw [if_pos ad,if_pos ad]
      change ((q:ℝ)*μ a.1.1 a.1.2 a.2)*(conditioned (coefficients k N (n+2) large) (selected f a)).mean
        (fun xs=>F a.1.1 a.1.2 a.2 xs) = _
      rw [fibre large f ad]
      rw [show (NativeLateMainFibre.original k N a.1.1 a.1.2 large (f a.1.1 a.1.2) a.2).mean
        (fun xs=>F a.1.1 a.1.2 a.2 xs)=G a.1.1 a.1.2 a.2 from rfl]
      ring
    · rw [if_neg ad,if_neg ad,zero_mul,mul_zero]
  simp_rw [point]
  change (prospective q M env).mean _=_
  rw [average]
  simp_rw [←mul_sum]
  rw [originalScale,NativeLateMainAccepted.disintegrate]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)

theorem mass {n q k N M : ℕ} [Fact q.Prime] (large : 64≤N.size) (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    (prospective q M env).mean (density (q:ℝ) (fun _=>coefficients k N (n+2) large) (selected f))=
      markedMean (originalSampler k N large) M f (fun _ _ (_ : ZMod q) _=>1) := by
  simpa only [Law.mean_const,mul_one] using (numerator large env f (fun _ _ (_ : ZMod q) _=>1))

theorem original {n q k N M : ℕ} [Fact q.Prime] (large : 64≤N.size) (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→Word→ℝ)
    (mp : 0<(prospective q M env).mean
      (density (q:ℝ) (fun _=>coefficients k N (n+2) large) (selected f))) :
    (marked (prospective q M env) (fun _=>coefficients k N (n+2) large) (selected f)).mean (read F)=
      markedMean (originalSampler k N large) M f F/
        markedMean (originalSampler k N large) M f (fun _ _ (_ : ZMod q) _=>1) := by
  rw [originalMomentFormula _ _ _ (q:ℝ) mp]
  exact congrArg₂ (fun a b : ℝ=>a/b) (numerator large env f F) (mass large env f)

theorem admissibleSupport {n q k N M : ℕ} (large : 64≤N.size) [Fact q.Prime] (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (pos : 0<(prospective q M env).mean (density (q:ℝ) (fun _=>coefficients k N (n+2) large) (selected f)))
    {z : Tape (Address q) Word}
    (hz : z∈(marked (prospective q M env) (fun _=>coefficients k N (n+2) large) (selected f)).support) :
    admissible q z.1.1.1 z.1.1.2 z.1.2 := by
  let p := prospective q M env
  let C := fun (_ : Address q)=>coefficients k N (n+2) large
  let R := selected (q:=q) f
  let j := joint p C
  let A := fun z : Tape (Address q) Word=>R z.1 z.2
  have dis : j.prob A=p.mean (fun a=>(C a).prob (R a)) := jointMean p C _
  have e : p.mean (density (q:ℝ) C R)=(q:ℝ)*j.prob A := by
    rw [dis]
    exact p.mean_scale (q:ℝ) _
  have m : 0<j.prob A := by
    change 0<p.mean (density (q:ℝ) C R) at pos
    rw [e] at pos
    exact pos_of_mul_pos_right pos (Nat.cast_nonneg q)
  change z∈(conditioned j A).support at hz
  rw [conditioned,dif_pos m] at hz
  exact (mem_filter.mp hz).2.1

theorem acceptedSupport {Ω : Type*} {P : Law Ω} (A : Ω→Prop) {x : Ω}
    (h : x∈(conditioned P A).support) : x∈P.support := by
  unfold conditioned at h
  split at h
  · exact (mem_filter.mp h).1
  · exact h

theorem sameRaw {n q k N M : ℕ} [Fact q.Prime] (large : 64≤N.size) (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→Word→ℝ)
    (mp : 0<PhysicalRootedLaw.count (NativeLateMainJointLaw.law k N M (n+2) large env)
      (PhysicalRootedLaw.mark (q:=q) f) (fun _=>1)) :
    let J := PhysicalRootedLaw.rooted (NativeLateMainJointLaw.law k N M (n+2) large env) (PhysicalRootedLaw.mark f) mp
    let J' := marked (prospective q M env) (fun _=>coefficients k N (n+2) large) (selected f)
    J.mean (NativeLateMainJointLaw.lift F)=J'.mean (read F) := by
  intro J J'
  let P := NativeLateMainJointLaw.law k N M (n+2) large env
  let R := PhysicalRootedLaw.mark (q:=q) f
  let X := fun (_ _ : ℕ) (_ : ZMod q) (_ : Word)=>(1:ℝ)
  have m := NativeLateMainJointLaw.original (k:=k) large env f X
  have mz : 0<(prospective q M env).mean
      (density (q:ℝ) (fun _=>coefficients k N (n+2) large) (selected f)) := by
    rw [mass large env f,←m]
    exact mp
  have h := PhysicalRootedLaw.mean P R mp (NativeLateMainJointLaw.lift F)
  change J.mean _=_ at h
  have mm : PhysicalRootedLaw.count P R (fun _=>1)=
      markedMean (originalSampler k N large) M f (fun _ _ (_ : ZMod q) _=>1) := m
  rw [h,NativeLateMainJointLaw.original (k:=k) large env f F,mm]
  exact (original large env f F mz).symm

theorem sameAccepted {n q k N M : ℕ} [Fact q.Prime] (large : 64≤N.size) (env : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→Word→ℝ) (A : Address q→Word→Prop)
    (mp : 0<PhysicalRootedLaw.count (NativeLateMainJointLaw.law k N M (n+2) large env)
      (PhysicalRootedLaw.mark (q:=q) f) (fun _=>1)) :
    let J := PhysicalRootedLaw.rooted (NativeLateMainJointLaw.law k N M (n+2) large env) (PhysicalRootedLaw.mark f) mp
    let J' := marked (prospective q M env) (fun _=>coefficients k N (n+2) large) (selected f)
    let B := fun z : PhysicalRootedLaw.Tape×ZMod q=>A (z.1.1,z.2) z.1.2
    let B' := fun z : Tape (Address q) Word=>A z.1 z.2
    J.prob B=J'.prob B' ∧
    (0<J.prob B → (conditioned J B).mean (NativeLateMainJointLaw.lift F)=(conditioned J' B').mean (read F)) := by
  intro J J' B B'
  have b : J.prob B=J'.prob B' :=
    sameRaw large env f (fun Q r t xs=>if A ((Q,r),t) xs then 1 else 0) mp
  refine ⟨b,fun pp=>?_⟩
  have d : J.mean (keep B (NativeLateMainJointLaw.lift F))=J'.mean (keep B' (read F)) :=
    sameRaw large env f (fun Q r t xs=>if A ((Q,r),t) xs then F Q r t xs else 0) mp
  rw [←conditionalIntegral,←conditionalIntegral,←b] at d
  exact (mul_right_inj' pp.ne').mp d

end NativeLateMainMixtureLaw
set_option linter.hashCommand false in
#print axioms NativeLateMainMixtureLaw.original
set_option linter.hashCommand false in
#print axioms NativeLateMainMixtureLaw.sameRaw
set_option linter.hashCommand false in
#print axioms NativeLateMainMixtureLaw.sameAccepted
set_option linter.hashCommand false in
#print axioms NativeLateMainMixtureLaw.admissibleSupport
