module

public import BitYExecuteLink

@[expose] public section

/-! Evaluation under the captured seed frames has a unique decoded
phase answer. The arbitrary unused environment cannot alter it. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000

open BitYBaseCalls (c e)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open BitYDispatch (entry call)
open BitYPhase (receipt receipt_eq)

noncomputable def argCall (k N : ℕ) (w : List Bool) :=
  call entry (.literal (num k)) (.literal (num N)) (.literal (.bits w))
    (.literal (num (mainDegree N-2))) (.literal (num (auxiliaryDegree k N-2)))

variable {k N : ℕ} (ready : BitPublicAttempt.Ready k N)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (w : List Bool)

theorem answer (ρ : T) :
    Eval (argCall k N w) ρ (receipt (BitXUncut.afterReached ready rh grh pos w)) := by
  have rule := YPrograms.correct.BitXUncut.atDegrees
  have s := ((rule ρ).app (nat_literal ρ k)).app (nat_literal ρ N)
  have t := (((s.app (erased ready ρ)).app (erased rh ρ)).app (erased grh ρ)).app (erased pos ρ)
  have bits : Realizes (RL RB) w (.literal (.bits w)) ρ := ⟨_,.literal,bool_bits w⟩
  have u := ((t.app bits).app (nat_literal ρ (mainDegree N-2))).app
    (nat_literal ρ (auxiliaryDegree k N-2))
  have m := congrArg (fun i : ℕ => i-2) (mainDegree_eq pos)
  have a := congrArg (fun i : ℕ => i-2) (auxiliaryDegree_eq (k:=k) pos)
  obtain ⟨_,ev,r⟩ := (u.app (erased m ρ)).app (erased a ρ)
  rw [receipt_eq r] at ev
  exact ev

noncomputable def loaded (k N : ℕ) (w : List Bool) (ρ x t : T) :=
  push t program (push x (second c e program) (env c e program k N w ρ))

theorem fix_result {ρ x t : T} {i : ℕ}
    (a : Eval (fstSeed c e) (env c e program k N w ρ) x)
    (b : Eval (sndSeed c e) (push x (second c e program) (env c e program k N w ρ)) t)
    (h : Visits program (loaded k N w ρ x t) i) :
    Within program (loaded k N w ρ x t) (receipt (BitXUncut.afterReached ready rh grh pos w)) i := by
  obtain ⟨y,v⟩ := h
  have inner : Eval (first c e program) (env c e program k N w ρ) y :=
    Eval.app .lam a (.app .lam b v.value)
  have fin : Eval (argCall k N w) ρ y := by
    unfold argCall
    rw [BitYReduced.installed,identical]
    exact Eval.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .lam
      .literal .lam) .literal .lam) .literal .lam) .literal .lam) .literal .lam)
      .literal .lam) .literal .lam) .literal .lam) .literal .lam) .literal .lam) .literal
      (.app .lam .lam inner)
  rwa [← BitYProbeCount.evaluation_unique fin (answer ready rh grh pos w ρ)]

end
end BitYExecute
#print axioms BitYExecute.fix_result
