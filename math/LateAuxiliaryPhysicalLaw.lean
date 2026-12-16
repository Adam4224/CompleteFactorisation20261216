module

public import LateAuxiliaryPrimeUniform
public import PhysicalRootedLaw
public import FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. Identify the late auxiliary laws with the physical
rational draw and the same finite coefficient word used by the count. -/
noncomputable section
namespace LateAuxiliaryPhysicalLaw

open Finset FiniteExpectation OriginalFieldLaw FifthIncoming
open LateAuxiliaryRationalTape NativeAuxiliaryAcceptedCount
open NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open PhysicalAuxiliaryCountLaw AuxiliaryTaggedEnergy
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 17500

variable {N : ℕ} (S : Setup N)

def raw : Law PhysicalRootedLaw.Tape :=
  joint (PhysicalUnmarkedLaw.rational S.height S.env) (fun _=>coeff S.n N S.jp)

def place (z : PhysicalRootedLaw.Tape×ZMod S.q) : Joint (q:=S.q) Word :=
  ⟨⟨z.1.1.1,(z.1.1.2,z.2)⟩,z.1.2⟩

def mark (z : PhysicalRootedLaw.Tape) (a : ZMod S.q) : Prop :=
  IsUnit ((z.1.2:ZMod S.q)-(z.1.1:ZMod S.q)*a) ∧
    rootTest S.f ⟨z.1.1,(z.1.2,a)⟩ z.2

def setup (z : PhysicalRootedLaw.Tape) : Prop :=
  S.acceptedOnly (place S (z,0))

theorem setupPlace (z : PhysicalRootedLaw.Tape×ZMod S.q) :
    S.acceptedOnly (place S z) ↔ setup S z.1 := by rfl

theorem unmarked (q1 : S.q=1) (z : PhysicalRootedLaw.Tape) (a : ZMod S.q) : mark S z a := by
  haveI : Subsingleton (ZMod S.q) := q1.symm ▸ (inferInstance : Subsingleton (ZMod 1))
  have e : (z.1.2:ZMod S.q)-(z.1.1:ZMod S.q)*a=1 := Subsingleton.elim _ _
  exact ⟨e.symm ▸ isUnit_one,Or.inl q1⟩

theorem wordLength {σ j : ℕ} (sp : 0<σ) (jp : 0<j) {d : ℕ}
    {xs : List (Option ℤ)} (h : xs∈(OriginalFiniteCoefficientLaw.vectors σ j sp jp d).support) :
    xs.length=d := by
  classical
  induction d generalizing xs with
  | zero =>
    have e : xs=[] := mem_singleton.mp h
    simp only [e,List.length_nil]
  | succ d ih =>
    rcases (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp h with ⟨⟨x,ys⟩,mem,rfl⟩
    have hy : ys∈(OriginalFiniteCoefficientLaw.vectors σ j sp jp d).support :=
      (mem_sigma.mp mem).2
    simp only [List.length_cons,ih hy]

theorem physicalMark (p : S.q.Prime) {z : PhysicalRootedLaw.Tape} (h : z∈(raw S).support)
    (a : ZMod S.q) : mark S z a ↔ PhysicalRootedLaw.mark S.f z a := by
  letI : Fact S.q.Prime := ⟨p⟩
  have q1 : S.q≠1 := p.ne_one
  have w : z.2∈(coeff S.n N S.jp).support := (mem_sigma.mp h).2
  have L : z.2.length=S.n+2 := wordLength _ _ w
  have eq : IsUnit ((z.1.2:ZMod S.q)-(z.1.1:ZMod S.q)*a) ↔ admissible S.q z.1.1 z.1.2 a := by
    rw [isUnit_iff_ne_zero,sub_ne_zero]
    rfl
  unfold mark PhysicalRootedLaw.mark
  rw [eq,rootTest,or_iff_right q1]
  by_cases ad : admissible S.q z.1.1 z.1.2 a
  · rw [and_iff_right ad]
    exact (FifthIncomingDebit.markSupport _ a ad L).symm
  · unfold FifthIncomingPublic.marked
    simp only [ad,false_and]

theorem integral (F : Joint (q:=S.q) Word→ℝ) :
    S.proposal.mean (keep S.markedOnly F)=
      PhysicalRootedLaw.count (raw S) (mark S) (fun z=>F (place S z))/S.q := by
  let C:=coeff S.n N S.jp
  let G:=fun Q r (a : ZMod S.q) xs=>
    if mark S ⟨(Q,r),xs⟩ a then F ⟨⟨Q,(r,a)⟩,xs⟩ else 0
  unfold LateAuxiliaryRationalTape.Setup.proposal
  rw [OriginalFieldLaw.jointMean]
  have eqlaw : (uniformAddresses (q:=S.q) S.env).mean
      (fun z=>C.mean (fun xs=>keep S.markedOnly F ⟨z,xs⟩))=
      (uniformAddresses (q:=S.q) S.env).mean (fun z=>C.mean (G z.1 z.2.1 z.2.2)) := by
    apply Law.congr
    intro z hz
    obtain ⟨Q,r,a⟩:=z
    have hm : (⟨Q,(r,a)⟩ : Address S.q) ∈ rawAddresses S.q S.height := hz
    obtain ⟨hQ,ht⟩:=mem_sigma.mp hm
    have hr := (mem_product.mp ht).1
    apply Law.congr
    intro xs _
    have eq : S.markedOnly ⟨⟨Q,(r,a)⟩,xs⟩ ↔ mark S ⟨(Q,r),xs⟩ a := by
      simp only [LateAuxiliaryRationalTape.Setup.markedOnly,restriction,addresses_mem,labels,mem_filter,
        mem_product,mem_univ,hQ,hr,and_true,true_and,mark]
    exact if_congr eq rfl rfl
  rw [eqlaw,uniformMean,rawAddresses,sum_sigma]
  unfold PhysicalRootedLaw.count raw
  have e := PhysicalUnmarkedLaw.integrate C S.height S.env (fun Q r xs=>∑a : ZMod S.q,G Q r a xs)
  change _=((joint (PhysicalUnmarkedLaw.rational S.height S.env) (fun _=>C)).mean
    (fun z=>∑a : ZMod S.q,G z.1.1 z.1.2 a z.2))/S.q
  rw [e]
  unfold originalMean
  rw [div_div]
  simp only [sum_product]
  congr 2
  funext Q
  apply sum_congr rfl
  intro r _
  simp only [Law.mean,mul_sum]
  exact sum_comm

theorem rawMass :
    S.proposal.prob S.markedOnly=PhysicalRootedLaw.count (raw S) (mark S) (fun _=>1)/S.q :=
  integral S (fun _=>1)

theorem acceptedIntegral (F : Joint (q:=S.q) Word→ℝ) :
    S.proposal.mean (keep S.accepts F)=
      PhysicalRootedLaw.count (raw S) (mark S) (fun z=>if setup S z.1 then F (place S z) else 0)/S.q := by
  rw [show (fun z=>if setup S z.1 then F (place S z) else 0) =
      (fun z=>keep S.acceptedOnly F (place S z)) by
        funext z
        exact (if_congr (setupPlace S z) rfl rfl).symm]
  rw [←integral]
  apply Law.congr
  intro z _
  by_cases a : S.markedOnly z <;> by_cases b : S.acceptedOnly z <;> simp [keep,LateAuxiliaryRationalTape.Setup.accepts,a,b]

theorem acceptedMass :
    S.proposal.prob S.accepts=
      PhysicalRootedLaw.count (raw S) (mark S) (fun z=>if setup S z.1 then 1 else 0)/S.q :=
  acceptedIntegral S (fun _=>1)

theorem originalMean (m : 0<PhysicalRootedLaw.count (raw S) (mark S) (fun _=>1))
    (F : Joint (q:=S.q) Word→ℝ) :
    (OriginalFieldLaw.marked (uniformAddresses (q:=S.q) S.env) (fun _=>coeff S.n N S.jp)
      (restriction (M:=S.height) S.f)).mean F =
      (PhysicalRootedLaw.rooted (raw S) (mark S) m).mean (fun z=>F (place S z)) := by
  change (conditioned S.proposal S.markedOnly).mean F=_
  have eq := conditionalIntegral S.proposal S.markedOnly F
  rw [rawMass,integral] at eq
  rw [PhysicalRootedLaw.mean]
  apply (eq_div_iff m.ne').mpr
  apply mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr S.qp.ne') : ((S.q:ℝ)⁻¹)≠0)
  simpa only [div_eq_mul_inv,mul_assoc,mul_comm (PhysicalRootedLaw.count (raw S) (mark S) (fun _=>1))
    ((S.q:ℝ)⁻¹),←mul_left_comm] using (mul_comm _ _).trans eq

theorem acceptedMean (m : 0<PhysicalRootedLaw.count (raw S) (mark S) (fun _=>1))
    (ap : 0<S.proposal.prob S.accepts) (F : Joint (q:=S.q) Word→ℝ) :
    S.law.mean F=
      (conditioned (PhysicalRootedLaw.rooted (raw S) (mark S) m) (fun z=>setup S z.1)).mean
      (fun z=>F (place S z)) := by
  let C := PhysicalRootedLaw.count (raw S) (mark S)
  have c : 0<C (fun z=>if setup S z.1 then 1 else 0) :=
    (div_pos_iff_of_pos_right (Nat.cast_pos.mpr S.qp)).mp ((acceptedMass S) ▸ ap)
  have ae := conditionalIntegral S.proposal S.accepts F
  change S.proposal.prob S.accepts*S.law.mean F=_ at ae
  rw [acceptedMass,acceptedIntegral] at ae
  rw [PhysicalRootedLaw.accepted _ _ _ _ c]
  apply (eq_div_iff c.ne').mpr
  change S.law.mean F*C (fun z=>if setup S z.1 then 1 else 0)=_
  apply mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr S.qp.ne') : ((S.q:ℝ)⁻¹)≠0)
  rw [mul_assoc,←div_eq_mul_inv,mul_comm]
  rw [←div_eq_mul_inv]
  exact ae

theorem unmarkedCount (one : S.q=1) (G : PhysicalRootedLaw.Tape→ℝ) :
    PhysicalRootedLaw.count (raw S) (mark S) (fun z=>G z.1)=(raw S).mean G := by
  unfold PhysicalRootedLaw.count
  apply Law.congr
  intro z _
  simp only [unmarked S one,if_true,sum_const,card_univ,ZMod.card,one,one_nsmul]

end LateAuxiliaryPhysicalLaw
#print axioms LateAuxiliaryPhysicalLaw.physicalMark
#print axioms LateAuxiliaryPhysicalLaw.originalMean
#print axioms LateAuxiliaryPhysicalLaw.acceptedMean
