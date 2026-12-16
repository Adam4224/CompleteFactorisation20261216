module

public import PhysicalPublicContinuation
public import LatePrivateArray
public import LateAuxiliaryRoutedPivot

@[expose] public section

/-! Astra 6.2. A stopped public log selects one ordered pivot search and
only the matrix coins for its returned list. Both early factors and an
empty auxiliary queue are handled by the same finite probability law. -/
noncomputable section
namespace LatePublicContinuation
open MainPrivateScreenScan MainPrivateJointSign
open Finset MainInternalChildLoop MainPrivatePostQuota MainPrivateEpochProbability
open PrivateVirtualUniform MainPrivateObservedLedger MainPrivateStoppedDriver
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiAdaptiveTranscript PrivateWordProduct
open PublicPivotFinishLaw (after afterCoins)
open LateAddressedSlots (Source ArrayBook tapes)
open scoped Classical BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
set_option synthInstance.maxSize 4096

section Local
variable {N : ℕ} {W : Type} [Fintype W] [Nonempty W] {F : Type} {Cert : Type*}
variable (get : W→Outcome N (PublicPivotFinishLaw.Pivots F))
variable (S : PublicPivotFinishLaw.Pivots F→Type) [∀w,Fintype (S w)] [∀w,Nonempty (S w)]
variable (solve : (w : PublicPivotFinishLaw.Pivots F)→S w→Reply N Cert)
abbrev MatrixBook := (a : W)→afterCoins S (get a)
def finish (z : W×MatrixBook get S) := after S solve (get z.1) (z.2 z.1)

theorem afterRate (ε ρ : ℝ) (r0 : 0≤ρ) (r1 : ρ≤1)
    (exhausted : prob (fun a : W=>(get a).failedFlag=true)≤ε)
    (rate : ∀a w,get a=.row w → ρ≤prob (fun z : S w=>ReplySuccess (solve w z))) :
    (1-ε)*ρ≤prob (fun z=>ReplySuccess (finish get S solve z)) := by
  let B:=MatrixBook get S
  let stage (a : W) (b : B) := ReplySuccess (after S solve (get a) (b a))
  change _ ≤ prob (fun ab : W×B=>stage ab.1 ab.2)
  rw [prob_prod stage]
  have point (a : W) : ρ*(1-indicator ((get a).failedFlag=true))≤prob (stage a) := by
    have coord := prob_pi_at (A:=fun i : W=>afterCoins S (get i)) a (fun z=>ReplySuccess (after S solve (get a) z))
    change _≤prob (fun b : B=>ReplySuccess (after S solve (get a) (b a)))
    rw [show prob (fun b : B=>ReplySuccess (after S solve (get a) (b a)))=
      prob (fun z=>ReplySuccess (after S solve (get a) z)) from
        (congrArg (fun F : Fintype B => @prob _ F
          (fun b : B=>ReplySuccess (after S solve (get a) (b a)))) (Subsingleton.elim _ _)).trans coord]
    cases eq : get a with
    | failed => simp [after,ReplySuccess,Reply.divisor,Reply.output,indicator,Outcome.failedFlag,prob]
    | factor d hd =>
      simpa [after,ReplySuccess,Reply.divisor,indicator,Outcome.failedFlag,prob] using r1
    | row w => simpa [after,indicator,Outcome.failedFlag] using! (rate a w eq)
  have active : Nonempty W := inferInstance
  have cardNZ : (Fintype.card W:ℝ)≠0 := Nat.cast_ne_zero.mpr (@Fintype.card_pos _ _ active).ne'
  have avg : (∑ a : W,ρ*(1-indicator ((get a).failedFlag=true)))/(Fintype.card W:ℝ)=
      (1-prob (fun a : W=>(get a).failedFlag=true))*ρ := by
    simp only [mul_sub,mul_one,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,prob]
    field_simp <;> ring
  have up := avg_mono point
  rw [avg] at up
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left exhausted 1) r0).trans up

end Local

section Reached
variable {idx u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : Source (u*v)) (C : Caps) (pre : ArrayBook idx X raw)
abbrev Hist := PhysicalPublicContinuation.Hist u v raw
abbrev Draw := PhysicalPublicContinuation.Draw u v raw
def logOf (x : Draw (u:=u) (v:=v) (raw:=raw)) : Hist (u:=u) (v:=v) (raw:=raw) :=
  recorded raw C (tapes X pre) x.1 (endpointClasses x.1 x.2)
variable {FieldIndex Aux B : Type*} {K Atom Probe : FieldIndex→Type*}
variable [∀j,Field (K j)] [∀j,NumberField (K j)] [∀j,Fintype (Probe j)]
local notation "Out" => ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe)
variable (U : PhysicalPublicContinuation.Hist u v raw→Type) [∀l,Fintype (U l)] [∀l,Nonempty (U l)]
abbrev Coins := PublicReachedCoinLaw.Book (logOf X C pre) U
def post (act : ∀L : PhysicalPublicContinuation.Hist u v raw,U L→Reply (u*v) (Out L)) (b : Coins X C pre U) :
    Continuation (u:=u) (v:=v) (Payload:=Records) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) raw :=
  fun L=>PublicReachedCoinLaw.execute (logOf X C pre) U act (fun _=>Reply.failure) b L

theorem actual (act : ∀L : PhysicalPublicContinuation.Hist u v raw,U L→Reply (u*v) (Out L))
    (I : Classes u v) (ends : Fin raw→Classes u v) :
    let L:=recorded raw C (tapes X pre) I (endpointClasses I ends)
    (∑b : Coins X C pre U,if ReplySuccess (post X C pre U act b L) then PublicReachedCoinLaw.weight b else 0)=
      prob (fun t=>ReplySuccess (act L t)) :=
  PublicReachedCoinLaw.actual_weight (logOf X C pre) U act (fun _=>.failure) (I,ends) ReplySuccess
end Reached
end LatePublicContinuation
set_option linter.hashCommand false in
#print axioms LatePublicContinuation.actual
set_option linter.hashCommand false in
#print axioms LatePublicContinuation.afterRate
