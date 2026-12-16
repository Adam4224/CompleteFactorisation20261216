module

public import PhysicalUnmarkedLaw
public import FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The finite probability law of the original field and a marked root, with the root multiplicity in the normalizer. -/
noncomputable section
namespace PhysicalRootedLaw
open Finset FiniteExpectation OriginalFieldLaw FifthIncoming
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

variable {Ω S : Type*} [Fintype S]

def count (P : Law Ω) (R : Ω→S→Prop) (F : Ω×S→ℝ) : ℝ :=
  P.mean (fun z=>∑t : S,if R z t then F (z,t) else 0)

def weight (P : Law Ω) (R : Ω→S→Prop) (z : Ω×S) : ℝ :=
  if R z.1 z.2 then P.weight z.1 else 0

theorem sum (P : Law Ω) (R : Ω→S→Prop) (F : Ω×S→ℝ) :
    (∑z∈P.support ×ˢ (univ : Finset S),weight P R z*F z)=count P R F:=by
  rw [sum_product]
  unfold count Law.mean
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases rt : R x t <;> simp [weight,rt]

theorem total (P : Law Ω) (R : Ω→S→Prop) :
    (∑z∈P.support ×ˢ (univ : Finset S),weight P R z)=count P R (fun _=>1):=by
  simpa only [mul_one] using sum P R (fun _=>1)

def rooted (P : Law Ω) (R : Ω→S→Prop) (mp : 0<count P R (fun _=>1)) : Law (Ω×S):=
  Law.normalized (P.support ×ˢ univ) (weight P R) (fun z hz=>by
    unfold weight
    split
    · exact P.positive z.1 (mem_product.mp hz).1
    · rfl) ((total P R).symm ▸ mp)

theorem mean (P : Law Ω) (R : Ω→S→Prop) (mp : 0<count P R (fun _=>1)) (F : Ω×S→ℝ) :
    (rooted P R mp).mean F=count P R F/count P R (fun _=>1):=by
  simp only [rooted,Law.mean,Law.normalized,total]
  rw [←sum P R F,Finset.sum_div]
  exact sum_congr rfl (fun z _=>by ring)

theorem accepted (P : Law Ω) (R : Ω→S→Prop) (mp : 0<count P R (fun _=>1)) (A : Ω→Prop)
    (ap : 0<count P R (fun z=>if A z.1 then 1 else 0)) (F : Ω×S→ℝ) :
    (conditioned (rooted P R mp) (fun z=>A z.1)).mean F=
    count P R (fun z=>if A z.1 then F z else 0)/count P R (fun z=>if A z.1 then 1 else 0):=by
  let J:=rooted P R mp
  let a:=count P R (fun z=>if A z.1 then 1 else 0)
  let m:=count P R (fun _=>1)
  have aeq : J.prob (fun z=>A z.1)=a/m:=mean P R mp _
  have eq:=conditionalIntegral J (fun z=>A z.1) F
  rw [aeq,mean] at eq
  apply (eq_div_iff ap.ne').mpr
  have h:=congrArg (fun x : ℝ=>x*m) eq
  change _=count P R (fun z=>if A z.1 then F z else 0)/m*m at h
  change _=count P R (fun z=>if A z.1 then F z else 0)
  field_simp [show m≠0 from mp.ne'] at h
  simpa only [mul_comm] using h

abbrev Tape := OriginalFieldLaw.Tape (ℕ×ℕ) (List (Option ℤ))

def mark {d q : ℕ} (f : ℕ→ℕ→FieldIncidences.Form d) (z : Tape) (t : ZMod q) : Prop :=
  FifthIncomingPublic.marked z.1.1 z.1.2 (f z.1.1 z.1.2) t z.2

theorem original {d q : ℕ} [NeZero q] (N M : ℕ) (large : 64≤N.size)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (mp : 0<envSize M)
    (f : ℕ→ℕ→FieldIncidences.Form d) (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    let P:=OriginalFiniteCoefficientLaw.vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp d
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    count J (mark f) (fun z=>F z.1.1.1 z.1.1.2 z.2 z.1.2)=
      FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) M f F:=by
  intro P J
  let g:=fun Q r xs=>∑t : ZMod q,if FifthIncomingPublic.marked Q r (f Q r) t xs then F Q r t xs else 0
  have h:=PhysicalUnmarkedLaw.integrate P M mp g
  have e (Q r : ℕ) : P.mean (g Q r)=SamplerTransfer.vector
      (FifthIncomingPublic.originalSampler N large sp).mean d (g Q r):=by
    rw [FifthIncomingPublic.originalSamplerTape]
    exact OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  simp_rw [e] at h
  exact h
end PhysicalRootedLaw
#print axioms PhysicalRootedLaw.original
#print axioms PhysicalRootedLaw.accepted
