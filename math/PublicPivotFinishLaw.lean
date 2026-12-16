module

public import RetainedPivotExecution
public import PublicReachedCoinLaw

@[expose] public section

/-! Astra 6.2. A proper factor from the public pivot loop is absorbing.
Only an actual returned pivot list calls the solver, on fresh coins. -/
noncomputable section
namespace PublicPivotFinishLaw
open Finset MainInternalChildLoop MainPrivatePostQuota MainPrivateEpochProbability
open RetainedPivotExecution RetainedPivotQueue PrivateVirtualUniform PrivateWordProduct
open KalaiAdaptiveTranscript MainInternalRequestLoop
open scoped Classical BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

variable {N n : ℕ} {Obs R Cert : Type*} {F : Type} [Fintype F]
variable (T : ℕ→F→Type) [∀p f,Fintype (T p f)] [∀p f,Nonempty (T p f)]
variable (source : (p : ℕ)→(f : F)→T p f→Outcome N Word)
variable (fields : List F) (L : Log Obs Records R n)

abbrev Pivots (F : Type) := List ((ℕ×ℕ)×(F×Word))

variable (S : Pivots F→Type*) [∀w,Fintype (S w)] [∀w,Nonempty (S w)]
variable (solve : (w : Pivots F)→S w→Reply N Cert)

def afterCoins : Outcome N (Pivots F)→Type _
  | .row w => S w
  | _ => PUnit

instance afterFinite (x : Outcome N (Pivots F)) : Fintype (afterCoins S x) := by
  cases x <;> simp only [afterCoins] <;> infer_instance

instance afterLive (x : Outcome N (Pivots F)) : Nonempty (afterCoins S x) := by
  cases x <;> simp only [afterCoins] <;> infer_instance

def after : (x : Outcome N (Pivots F))→afterCoins S x→Reply N Cert
  | .row w,z => solve w z
  | .factor d hd,_ => .factor ⟨d,hd⟩
  | .failed,_ => .failure

abbrev Work := Tape (N:=N) T L
abbrev Book := (a : Work (N:=N) T L)→afterCoins S (RetainedPivotExecution.run T source fields L a)

def finish (bits : Work (N:=N) T L × Book T source fields L S) : Reply N Cert :=
  after S solve (RetainedPivotExecution.run T source fields L bits.1) (bits.2 bits.1)

theorem abort_price {scale : ℕ} (sp : 0<scale)
    (witness : ∀p∈demanded N L,∃f∈fields,scale*((univ : Finset (T p f)).filter
      (fun z=>(source p f z).failedFlag=true)).card≤Fintype.card (T p f)) :
    prob (fun a : Work (N:=N) T L=>(RetainedPivotExecution.run T source fields L a).failedFlag=true)≤
      ((demanded N L).length:ℝ)/scale := by
  let bad := (univ : Finset (Work (N:=N) T L)).filter (fun a=>(RetainedPivotExecution.run T source fields L a).failedFlag=true)
  apply prob_le_card_data _ bad (by intro a; simp [bad])
  have bound := completed_count T source scale fields L witness
  have h : (scale:ℝ)*((((univ : Finset (Work (N:=N) T L)).filter
      (fun a=>(RetainedPivotExecution.run T source fields L a).failedFlag=true)).card):ℝ)≤
      ((demanded N L).length:ℝ)*Fintype.card (Work (N:=N) T L) := by exact_mod_cast bound
  have active : Nonempty (Work (N:=N) T L) := PrivateFactorSearchLoop.liveCoins _ _
  have pos := @Fintype.card_pos _ _ active
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr sp)).mpr
  simpa only [mul_comm (scale:ℝ)] using h

theorem after_rate (ε ρ : ℝ) (r0 : 0≤ρ) (r1 : ρ≤1)
    (exhausted : prob (fun a : Work (N:=N) T L=>(RetainedPivotExecution.run T source fields L a).failedFlag=true)≤ε)
    (rate : ∀a w,RetainedPivotExecution.run T source fields L a=.row w →
        ρ≤prob (fun z : S w=>ReplySuccess (solve w z))) :
    (1-ε)*ρ≤
      prob (fun z=>ReplySuccess (finish T source fields L S solve z)) := by
  let W := Work (N:=N) T L
  let get (a : W) := RetainedPivotExecution.run T source fields L a
  let B := Book T source fields L S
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
  have active : Nonempty W := PrivateFactorSearchLoop.liveCoins _ _
  have cardNZ : (Fintype.card W:ℝ)≠0 := Nat.cast_ne_zero.mpr (@Fintype.card_pos _ _ active).ne'
  have avg : (∑ a : W,ρ*(1-indicator ((get a).failedFlag=true)))/(Fintype.card W:ℝ)=
      (1-prob (fun a : W=>(get a).failedFlag=true))*ρ := by
    simp only [mul_sub,mul_one,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,prob]
    field_simp <;> ring
  have up := avg_mono point
  rw [avg] at up
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left exhausted 1) r0).trans up

theorem successful {scale : ℕ} (sp : 0<scale) (ρ : ℝ) (r0 : 0≤ρ) (r1 : ρ≤1)
    (witness : ∀p∈demanded N L,∃f∈fields,scale*((univ : Finset (T p f)).filter
      (fun z=>(source p f z).failedFlag=true)).card≤Fintype.card (T p f))
    (rate : ∀a w,RetainedPivotExecution.run T source fields L a=.row w →
        ρ≤prob (fun z : S w=>ReplySuccess (solve w z))) :
    (1-((demanded N L).length:ℝ)/scale)*ρ≤
      prob (fun z=>ReplySuccess (finish T source fields L S solve z)) := by
  exact after_rate T source fields L S solve _ ρ r0 r1 (abort_price T source fields L sp witness) rate
end PublicPivotFinishLaw
