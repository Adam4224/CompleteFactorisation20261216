module

public import BitNumericalRationalSetup

@[expose] public section

/-! Evaluate the reached field guards on bounded finite coefficients.
The derivative is evaluated directly in the residue ring. -/
namespace BitNumericalFieldSetup
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open MainParentChildIncidences (tapeForm)
open GuardedPublicDependency (guardUnit ProperDivisor)
open BitNumericalRationalSetup (guard guard_eq finishGuard finishGuard_eq)
open Polynomial
open scoped BigOperators

set_option maxHeartbeats 1250000
set_option maxRecDepth 5800

def derivativeValue (N : ℕ) {d : ℕ} (F : Form d) (x : ZMod N) : ZMod N :=
  ∑ i : Fin (d+1), (F i:ZMod N)*(i.val:ZMod N)*x^(i.val-1)

theorem derivative_value (N : ℕ) {d : ℕ} (F : Form d) (x : ZMod N) :
    derivativeValue N F x=aeval x (derivative (PhysicalPublicPolynomial.polynomial F)) := by
  simp only [derivativeValue,PhysicalPublicPolynomial.polynomial,map_sum,derivative_monomial,
    aeval_monomial,Int.cast_mul,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro i _
  change (F i:ZMod N)*(i.val:ZMod N)*x^(i.val-1) =
    ((F i*(i.val:ℤ):ℤ):ZMod N)*x^(i.val-1)
  simp only [Int.cast_mul,Int.cast_natCast]

def run {N n : ℕ} [NeZero N] (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ)) :
    Outcome N (Form (n+2)) :=
  match guard (Q:ZMod N) with
  | .error e => finishGuard e
  | .ok () =>
    if none∈xs then .failed else
      let F := tapeForm Q r f xs
      let c := PhysicalFieldSetup.content F
      if c=1 then
        match guard (F (Fin.last (n+2)):ZMod N) with
        | .error e => finishGuard e
        | .ok () =>
          match guard (derivativeValue N F (PublicAnchorGuards.point N r Q)) with
          | .error e => finishGuard e
          | .ok () => .row F
      else if ok : c∣N ∧ 1<c ∧ c<N then .factor c ⟨ok.2.1,ok.2.2,ok.1⟩ else .failed

theorem run_eq {N n : ℕ} [NeZero N] (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ)) :
    run (N:=N) Q r f xs=PhysicalFieldSetup.run Q r f xs := by
  unfold run PhysicalFieldSetup.run
  simp only [guard_eq,finishGuard_eq,derivative_value]
  cases start : guardUnit (Q:ZMod N) with
  | error e => rfl
  | ok u =>
    simp only [Except.map,start]
    by_cases missing : none∈xs
    · simp only [if_pos missing]
    · simp only [if_neg missing]
      let F := tapeForm Q r f xs
      by_cases unit : PhysicalFieldSetup.content F=1
      · simp only [if_pos unit,F]
        cases lead : guardUnit (F (Fin.last (n+2)):ZMod N) with
        | error e => simp only [F,lead,Except.map]
        | ok u =>
          simp only [F,lead,Except.map]
          cases der : guardUnit (aeval (PublicAnchorGuards.point N ↑r ↑Q)
            (derivative (PhysicalPublicPolynomial.polynomial F))) <;> simp only [der,Except.map]
      · simp only [if_neg unit,F]
        by_cases proper : ProperDivisor N (PhysicalFieldSetup.content F)
        · have explicit : PhysicalFieldSetup.content F∣N ∧ 1<PhysicalFieldSetup.content F ∧ PhysicalFieldSetup.content F<N := proper
          simp only [F,dif_pos explicit,dif_pos proper]
        · have explicit : ¬(PhysicalFieldSetup.content F∣N ∧ 1<PhysicalFieldSetup.content F ∧ PhysicalFieldSetup.content F<N) := proper
          simp only [F,dif_neg explicit,dif_neg proper]

def finish {N n : ℕ} [NeZero N] (base : ℕ→ℕ→Form (n+2))
    (head : Outcome N (ℕ×ℕ)) (xs : List (Option ℤ)) : Outcome N (RoughInitializedSetupPacket.Accepted n) :=
  match head with
  | .failed => .failed
  | .factor d h => .factor d h
  | .row (Q,r) =>
    match run (N:=N) Q r (base Q r) xs with
    | .failed => .failed
    | .factor d h => .factor d h
    | .row F => .row ⟨Q,r,xs,F⟩

theorem finish_eq {N n : ℕ} [NeZero N] (base : ℕ→ℕ→Form (n+2))
    (head : Outcome N (ℕ×ℕ)) (xs : List (Option ℤ)) :
    finish base head xs=RoughInitializedSetupPacket.finish base head xs := by
  cases head with
  | failed => rfl
  | factor _ _ => rfl
  | row x =>
    obtain ⟨Q,r⟩ := x
    simp only [finish,RoughInitializedSetupPacket.finish,run_eq]
    rfl

end BitNumericalFieldSetup

set_option linter.hashCommand false in
#print axioms BitNumericalFieldSetup.finish_eq
