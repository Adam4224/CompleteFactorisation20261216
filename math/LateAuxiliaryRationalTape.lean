module

public import SamplingPrimeL1
public import NativeAuxiliarySamplerLaw

@[expose] public section

/-! Astra 6.2. The auxiliary denominator/offset law at the physical field
height, disintegrated on the same native finite proposal and guard. -/
noncomputable section
namespace LateAuxiliaryRationalTape

open Filter Finset Real FiniteExpectation OriginalFieldLaw
open FifthIncoming
open AuxiliaryPrintedScales (noise)
open AuxiliaryTaggedEnergy NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open PhysicalAuxiliaryCountLaw PhysicalFiniteSampler PhysicalAcceptedMoments
open SamplingPrimeThetaMoment SamplingPrimeTilt OriginalSignedRootTape
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

structure Setup (N : ℕ) where
  pos : 0<N
  n : ℕ
  height : ℕ
  f : ℕ→ℕ→FieldIncidences.Form (n+2)
  q : ℕ
  qpos : 0<q
  env : 0<envSize height

namespace Setup
variable {N : ℕ} (S : Setup N)

theorem qp : 0<S.q := S.qpos
instance : NeZero S.q := ⟨S.qp.ne'⟩
def jp : 0<N.size := Nat.size_pos.mpr S.pos

def proposal : Law (Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) :=
  joint (uniformAddresses (q:=S.q) S.env) (fun _=>coeff S.n N S.jp)

def markedOnly (z : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) : Prop :=
  restriction (M:=S.height) S.f z.1 z.2

def acceptedOnly (z : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) : Prop :=
  letI : NeZero N := ⟨S.pos.ne'⟩
  accept (N:=N) z.1.1 z.1.2.1 (S.f z.1.1 z.1.2.1) z.2

def accepts (z : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) : Prop :=
  S.markedOnly z ∧ S.acceptedOnly z

def law : Law (Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) := conditioned S.proposal S.accepts

def moment (j : ℕ) : ℝ := S.law.mean (fun z=>(value S.height z.1.1)^j)

def baseWeight (Q r : ℕ) (a : ZMod S.q) : ℝ :=
  letI : NeZero N := ⟨S.pos.ne'⟩
  let z : Address S.q := ⟨Q, (r,a)⟩
  (coeff S.n N S.jp).prob (fun xs=>rootTest S.f z xs ∧ accept (N:=N) Q r (S.f Q r) xs)

def weight (Q r : ℕ) : ℝ :=
  ∑ a : ZMod S.q, if IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) then S.baseWeight Q r a else 0

def scale : ℝ := if S.q=1 then 1 else (S.q:ℝ)/((S.q-1:ℕ):ℝ)
def normalized (Q r : ℕ) := S.scale*S.weight Q r

theorem scalePos : 0<S.scale := by
  unfold scale
  by_cases h : S.q=1
  · simp only [if_pos h,zero_lt_one]
  · rw [if_neg h]
    exact div_pos (Nat.cast_pos.mpr S.qp) (Nat.cast_pos.mpr (by have p:=S.qp;omega))

theorem weightNonunit (Q r : ℕ) (h : ¬IsUnit (Q:ZMod N)) : S.weight Q r=0 := by
  letI : NeZero N := ⟨S.pos.ne'⟩
  have no (xs) : ¬accept (N:=N) Q r (S.f Q r) xs :=
    NativeAuxiliaryAcceptedCount.forbidden (S.f Q r) h xs
  simp only [weight,baseWeight,Law.prob,no,and_false,if_false,Law.mean_const,ite_self,sum_const_zero]

theorem trialIntegral (u : ℕ→ℕ→ℝ) :
    S.proposal.mean (keep S.accepts (fun z=>u z.1.1 z.1.2.1))=
      originalMean S.height (fun Q r=>S.weight Q r*u Q r)/S.q := by
  let M:=S.height
  let C:=coeff S.n N S.jp
  letI : NeZero N := ⟨S.pos.ne'⟩
  unfold proposal
  rw [OriginalFieldLaw.jointMean]
  have eqlaw : (uniformAddresses (q:=S.q) S.env).mean
      (fun z=>C.mean (fun x=>keep S.accepts (fun v=>u v.1.1 v.1.2.1) ⟨z,x⟩))=
      (uniformAddresses (q:=S.q) S.env).mean (fun z=>
        if IsUnit ((z.2.1:ZMod S.q)-(z.1:ZMod S.q)*z.2.2)
          then S.baseWeight z.1 z.2.1 z.2.2*u z.1 z.2.1 else 0) := by
    apply Law.congr
    intro z hz
    obtain ⟨Q, r, a⟩:=z
    have hm : (⟨Q,(r,a)⟩ : Address S.q) ∈ rawAddresses S.q M := hz
    obtain ⟨hQ,ht⟩:=mem_sigma.mp hm
    have hr := (mem_product.mp ht).1
    have mark (xs : List (Option ℤ)) : S.accepts ⟨⟨Q,(r,a)⟩,xs⟩ ↔
        IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) ∧
          (rootTest S.f (⟨Q,(r,a)⟩ : Address S.q) xs ∧ accept (N:=N) Q r (S.f Q r) xs) := by
      simp only [accepts,markedOnly,acceptedOnly,restriction,addresses_mem,labels,mem_filter,mem_product,mem_univ,
        hQ,hr,and_true,true_and]
      tauto
    by_cases valid : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a)
    · rw [if_pos valid]
      have F (xs) : keep S.accepts (fun v=>u v.1.1 v.1.2.1) ⟨⟨Q,(r,a)⟩,xs⟩ =
          u Q r*(if rootTest S.f ⟨Q,(r,a)⟩ xs ∧ accept (N:=N) Q r (S.f Q r) xs then 1 else 0) := by
        simp only [keep,mark,valid,true_and]
        split <;> simp
      simp_rw [F,Law.mean_scale]
      rw [mul_comm,baseWeight,Law.prob]
      apply congrArg (fun z : ℝ=>z*u Q r)
      apply C.congr
      intro xs _
      split_ifs <;> rfl
    · rw [if_neg valid,←C.mean_const 0]
      apply C.congr
      intro xs _
      unfold keep
      exact if_neg (fun h=>valid ((mark xs).mp h).1)
  rw [eqlaw,uniformMean,rawAddresses,sum_sigma]
  simp only [sum_product,weight,sum_mul]
  unfold originalMean
  rw [div_div]
  congr 2
  funext Q
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  split <;> simp

theorem momentEq (j : ℕ) (p : 0<S.proposal.prob S.accepts) :
    S.moment j=weighted S.height j S.normalized := by
  have a := conditionalIntegral S.proposal S.accepts (fun z=>(value S.height z.1.1)^j)
  have b := S.trialIntegral (fun _ _=>1)
  change S.proposal.prob S.accepts=_ at b
  simp only [mul_one] at b
  rw [S.trialIntegral (fun Q _=>(value S.height Q)^j)] at a
  have ratio : S.moment j=
      (originalMean S.height (fun Q r=>S.weight Q r*(value S.height Q)^j)/S.q)/
        (S.proposal.prob S.accepts) :=
    (eq_div_iff p.ne').mpr ((mul_comm _ _).trans a)
  rw [ratio,b,div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr S.qp.ne')]
  exact (SamplingPrimeL1.weightedScale _ _ _ S.scalePos.ne' _).symm


theorem weightOne (h : S.q=1) (Q r : ℕ) :
    S.normalized Q r=(coeff S.n N S.jp).prob (fun xs=>S.acceptedOnly ⟨⟨Q,(r,0)⟩,xs⟩) := by
  have allUnit (a : ZMod S.q) : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) := by
    have eq : (r:ZMod S.q)-(Q:ZMod S.q)*a=1 := by
      haveI : Subsingleton (ZMod S.q) := h.symm ▸ (inferInstance : Subsingleton (ZMod 1))
      exact Subsingleton.elim _ _
    rw [eq]
    exact isUnit_one
  simp only [normalized,scale,if_pos h,one_mul,weight,baseWeight,allUnit,if_true,rootTest,
    true_or,true_and,acceptedOnly,sum_const,card_univ,ZMod.card,h,Nat.cast_one,nsmul_eq_mul,one_mul]

theorem baseWeightSplit (h : S.q≠1) (Q r : ℕ) (a : ZMod S.q) :
    letI : NeZero N := ⟨S.pos.ne'⟩
    finiteMass N.size (noise N) (FifthChildRootLaw.event (Q:=Q) (r:=r) (S.f Q r) a)*
      (tape (Q:=Q) (r:=r) N S.jp (S.f Q r) a).prob (accept (N:=N) Q r (S.f Q r))=
    S.baseWeight Q r a := by
  letI : NeZero N := ⟨S.pos.ne'⟩
  let C := coeff S.n N S.jp
  let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (S.f Q r) a
  let E := PhysicalFiniteSampler.accepts id R
  let A := accept (N:=N) Q r (S.f Q r)
  have test : rootTest S.f (⟨Q,(r,a)⟩ : Address S.q)=E := by
    funext xs
    simp only [rootTest,h,false_or,E,R]
  have pEq : C.prob E=finiteMass N.size (noise N) R := PhysicalMarkedGuardMeasure.mass _ _ _ _ _
  rw [←pEq]
  unfold baseWeight
  simp only [test,tape,if_neg h]
  change C.prob E*(conditioned C E).prob A=C.prob (fun xs=>E xs ∧ A xs)
  change C.prob E*(conditioned C E).mean (fun xs=>if A xs then 1 else 0)=_
  rw [conditionalIntegral,Law.prob]
  apply C.congr
  intro xs _
  by_cases e : E xs <;> by_cases a : A xs <;> simp [keep,e,a]

end Setup

theorem sequential {N : ℕ} (S : Setup N) (pos : 0<S.proposal.prob S.accepts) (F : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word→ℝ) :
    (conditioned (OriginalFieldLaw.marked (uniformAddresses (q:=S.q) S.env) (fun _=>coeff S.n N S.jp)
      (restriction (M:=S.height) S.f)) S.acceptedOnly).mean F=S.law.mean F := by
  let P:=S.proposal
  let A:=S.markedOnly
  let B:=S.acceptedOnly
  let P' := conditioned P A
  let U := fun x=>A x ∧ B x
  have ab : P.prob A*P'.prob B=P.prob U := by
    change P.prob A*(conditioned P A).mean (fun x=>if B x then 1 else 0)=_
    rw [conditionalIntegral,Law.prob]
    apply P.congr
    intro x _
    by_cases s : A x <;> by_cases t : B x <;> simp [keep,U,s,t]
  have abF : P.prob A*P'.mean (keep B F)=P.mean (keep U F) := by
    rw [conditionalIntegral]
    apply P.congr
    intro x _
    by_cases s : A x <;> by_cases t : B x <;> simp [keep,U,s,t]
  have f := conditionalIntegral P' B F
  have g := conditionalIntegral P U F
  change (conditioned P' B).mean F=(conditioned P U).mean F
  apply mul_left_cancel₀ (show P.prob U≠0 from pos.ne')
  rw [g,←abF,←f,←ab,mul_assoc]

end LateAuxiliaryRationalTape
#print axioms LateAuxiliaryRationalTape.Setup.momentEq
#print axioms LateAuxiliaryRationalTape.sequential
