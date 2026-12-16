module

public import PrivateVirtualUniform
public import NativeProbeProposalPopulation

@[expose] public section

/-! Astra 6.2. Literal first-success scan of independently sampled raw
probe trials, with the finite cap charged before conditioning. -/
noncomputable section
namespace NativeProbeFirstSuccess

open PrivateVirtualUniform Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

def run {A B : Type*} (trial : A → Option B) : (m : ℕ) → (Fin m → A) → Option B
  | 0, _ => none
  | m+1, t =>
    match trial (t 0) with
    | none => run trial m (fun i => t i.succ)
    | some y => some y

def splitTape {A : Type*} (m : ℕ) : (Fin (m+1) → A) ≃ A × (Fin m→A) where
  toFun t := (t 0, fun j => t j.succ)
  invFun t := Fin.cases t.1 t.2
  left_inv t := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv t := by cases t; rfl

private theorem none_ne_some {B : Type*} (y : B) : (none:Option B) ≠ some y := by
  intro h
  cases h

variable {A B : Type*} [Fintype A] [Nonempty A] (trial : A → Option B)

theorem return_step (m : ℕ) (y : B) :
    prob (fun t : Fin (m+1)→A => run trial (m+1) t=some y) =
      prob (fun a=>trial a=some y) +
        prob (fun a=>trial a=none) * prob (fun t : Fin m→A => run trial m t=some y) := by
  let E := (splitTape (A:=A) m).symm
  have probabilities := prob_equiv E (fun t=>run trial (m+1) t=some y)
  rw [← probabilities]
  change (prob (fun t : A×(Fin m→A) => run trial (m+1) (Fin.cases t.1 t.2)=some y)) = _
  rw [prob_prod (fun a (t:Fin m→A) => run trial (m+1) (Fin.cases a t)=some y)]
  have term (a : A) :
      prob (fun t : Fin m→A => run trial (m+1) (Fin.cases a t)=some y) =
      indicator (trial a=some y) +
        indicator (trial a=none) * prob (fun t : Fin m→A => run trial m t=some y) := by
    cases h : trial a with
    | none =>
      have e : ∀ t : Fin m→A, run trial (m+1) (Fin.cases a t) = run trial m t := by
        intro t
        simp only [run,Fin.cases_zero,h,Fin.cases_succ]
      simp only [e,h,none_ne_some,Option.some_ne_none,indicator,if_false,if_true,one_mul,zero_add]
    | some z =>
      have e : ∀ t : Fin m→A, run trial (m+1) (Fin.cases a t) = some z := by
        intro t
        simp only [run,Fin.cases_zero,h]
      simp only [e,h,Option.some.injEq,none_ne_some,Option.some_ne_none,indicator,if_false,zero_mul,add_zero]
      exact avg_const _
  simp_rw [term]
  rw [sum_add_distrib,← sum_mul,add_div]
  unfold prob
  ring

theorem exhaustion (m : ℕ) :
    prob (fun t : Fin m→A => run trial m t=none) = (prob (fun a => trial a=none))^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    simpa only [run,prob,indicator,if_true] using avg_const (A:=Fin 0→A) 1
  | succ m ih =>
    let E := (splitTape (A:=A) m).symm
    have probabilities := prob_equiv E (fun t=>run trial (m+1) t=none)
    rw [← probabilities]
    change (prob (fun t : A×(Fin m→A) => run trial (m+1) (Fin.cases t.1 t.2)=none)) = _
    rw [prob_prod (fun a (t:Fin m→A) => run trial (m+1) (Fin.cases a t)=none)]
    have term (a : A) :
        prob (fun t : Fin m→A => run trial (m+1) (Fin.cases a t)=none) =
        indicator (trial a=none) * prob (fun t : Fin m→A => run trial m t=none) := by
      cases h : trial a with
      | none =>
        have e : ∀ t : Fin m→A, run trial (m+1) (Fin.cases a t) = run trial m t := by
          intro t
          simp only [run,Fin.cases_zero,h,Fin.cases_succ]
        simp only [e,h,indicator,if_true,one_mul]
      | some z =>
        have e : ∀ t : Fin m→A, run trial (m+1) (Fin.cases a t) = some z := by
          intro t
          simp only [run,Fin.cases_zero,h]
        simp only [e,h,none_ne_some,Option.some_ne_none,indicator,if_false,zero_mul,prob_false]
    simp_rw [term]
    rw [← sum_mul,ih,pow_succ]
    unfold prob
    ring

theorem equal_return (m : ℕ) {y z : B}
    (same : prob (fun a=>trial a=some y)=prob (fun a=>trial a=some z)) :
    prob (fun t : Fin m→A => run trial m t=some y) =
      prob (fun t : Fin m→A => run trial m t=some z) := by
  induction m with
  | zero => simp only [run,none_ne_some,Option.some_ne_none,prob_false]
  | succ m ih => rw [return_step,return_step,same,ih]

end NativeProbeFirstSuccess
