module

public import PhysicalFieldSetupCoefficients

@[expose] public section

/-! Astra 6.2. On the actual physical setup, Q, content and leading
coefficient have only usable or verified-factor branches. The finite
soft price is consequently the exhaustion/derivative event. -/
noncomputable section
namespace PhysicalFieldSetup
open Finset Polynomial
open FieldIncidences (Form evaluation)
open MainParentChildIncidences (tapeForm)
open PhysicalPublicPolynomial (polynomial)
open PublicAnchorGuards (point)
open GuardedPublicDependency (Failure guardUnit ProperDivisor)
open MainInternalChildLoop (Outcome)
open scoped Classical BigOperators
set_option maxRecDepth 17000
set_option maxHeartbeats 5500000

def content {degree : ℕ} (f : Form degree) : ℕ := (univ : Finset (Fin (degree+1))).gcd (fun i=>(f i).natAbs)

theorem contentEntry {degree : ℕ} (f : Form degree) (i : Fin (degree+1)) :
    content f∣(f i).natAbs := by
  unfold content
  apply gcd_dvd
  exact mem_univ _

theorem contentInput {N degree Q r : ℕ} (f : Form degree)
    (anchor : evaluation f (r,Q)=(N:ℤ)) : content f∣N := by
  have val : (content f:ℤ)∣evaluation f (r,Q) := by
    unfold evaluation ProjectiveRoots.homogeneous
    apply Finset.dvd_sum
    intro i _
    have z : (content f:ℤ)∣f i := Int.natAbs_dvd_natAbs.mp (by simpa using contentEntry f i)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _
  rw [anchor] at val
  exact Int.natCast_dvd_natCast.mp val

def stopFailure {N : ℕ} {W : Type} : Failure N→Outcome N W
  | .zero => .failed
  | .factor d ok => .factor d ⟨ok.2.1,ok.2.2,ok.1⟩

def run {N n : ℕ} [NeZero N] (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ)) : Outcome N (Form (n+2)) :=
  match guardUnit (Q:ZMod N) with
  | .error e => stopFailure e
  | .ok _ =>
    if none∈xs then .failed else
      let F := tapeForm Q r f xs
      if content F=1 then
        match guardUnit (F (Fin.last (n+2)):ZMod N) with
        | .error e => stopFailure e
        | .ok _ =>
          match guardUnit (aeval (point N r Q) (derivative (polynomial F))) with
          | .error e => stopFailure e
          | .ok _ => .row F
      else if ok : ProperDivisor N (content F) then .factor _ ⟨ok.2.1,ok.2.2,ok.1⟩ else .failed

private theorem unitOfGuard {N : ℕ} [NeZero N] {z : ZMod N} {u}
    (_done : guardUnit z=.ok u) : IsUnit z := by
  exact u.property ▸ u.val.isUnit

theorem failuresOnly {N n : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ))
    (lo : 1<Q) (hi : Q<N)
    (anchor : evaluation (tapeForm Q r f xs) (r,Q)=(N:ℤ))
    (nonzero : tapeForm Q r f xs (Fin.last (n+2))≠0)
    (small : none∉xs → (tapeForm Q r f xs (Fin.last (n+2))).natAbs<N)
    (failed : (run (N:=N) Q r f xs).failedFlag=true) :
    IsUnit (Q:ZMod N) ∧ AuxiliaryPhysicalSetupGuard.discarded N Q r f xs := by
  let F := tapeForm Q r f xs
  let A := F (Fin.last (n+2))
  have qNz : (Q:ZMod N)≠0 := by
    intro z
    exact not_le_of_gt hi (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff Q N).mp z))
  cases hq : guardUnit (Q:ZMod N) with
  | error err =>
    cases err with
    | zero => exact (qNz ((GuardedPublicDependency.guardUnit_zero_iff _).mp hq)).elim
    | factor j goods => simp [run,hq,stopFailure,Outcome.failedFlag] at failed
  | ok u =>
    refine ⟨unitOfGuard hq,?_⟩
    by_cases lost : none∈xs
    · exact Or.inl lost
    have anz : (A:ZMod N)≠0 := PublicAnchorGuards.residue_ne_zero_of_small A nonzero (small lost)
    have aa : 0<A.natAbs := Int.natAbs_pos.mpr nonzero
    have cv : content F∣A.natAbs := contentEntry F _
    have cpos : 0<content F := Nat.pos_of_ne_zero (fun z=>aa.ne' (Nat.eq_zero_of_zero_dvd (z ▸ cv)))
    by_cases only : content F=1
    · cases al : guardUnit (A:ZMod N) with
      | error err =>
        cases err with
        | zero => exact (anz ((GuardedPublicDependency.guardUnit_zero_iff _).mp al)).elim
        | factor d proper =>
          change guardUnit (tapeForm Q r f xs (Fin.last (n+2)):ZMod N)=_ at al
          simp [run,hq,lost,show content (tapeForm Q r f xs)=1 from only,al,stopFailure,Outcome.failedFlag] at failed
      | ok Aunit =>
        change guardUnit (tapeForm Q r f xs (Fin.last (n+2)):ZMod N)=_ at al
        let z := aeval (point N r Q) (derivative (polynomial F))
        cases dr : guardUnit z with
        | error err =>
          cases err with
          | zero => exact Or.inr dr
          | factor d prop =>
            change guardUnit (aeval (point N r Q) (derivative (polynomial (tapeForm Q r f xs))))=_ at dr
            simp [run,hq,lost,show content (tapeForm Q r f xs)=1 from only,al,dr,stopFailure,Outcome.failedFlag] at failed
        | ok du =>
          change guardUnit (aeval (point N r Q) (derivative (polynomial (tapeForm Q r f xs))))=_ at dr
          simp [run,hq,lost,show content (tapeForm Q r f xs)=1 from only,al,dr,Outcome.failedFlag] at failed
    · have proper : ProperDivisor N (content F) :=
        ⟨contentInput F anchor,by omega,(Nat.le_of_dvd aa cv).trans_lt (small lost)⟩
      have rel : ¬content (tapeForm Q r f xs)=1 := only
      have good : ProperDivisor N (content (tapeForm Q r f xs)) := proper
      simp [run,hq,lost,rel,good,Outcome.failedFlag] at failed

structure ValidField {N n : ℕ} [NeZero N] (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ))
    (F : Form (n+2)) : Prop where
  coefficients : F=tapeForm Q r f xs
  qUnit : IsUnit (Q:ZMod N)
  complete : none∉xs
  primitive : content F=1
  leadUnit : IsUnit (F (Fin.last (n+2)):ZMod N)
  derivativeUnit : IsUnit (aeval (point N r Q) (derivative (polynomial F)))

theorem returned {N n : ℕ} [NeZero N] (Q r : ℕ) (f : Form (n+2)) (xs : List (Option ℤ))
    (F : Form (n+2)) (ret : run (N:=N) Q r f xs=.row F) : ValidField (N:=N) Q r f xs F := by
  unfold run at ret
  cases hQ : guardUnit (Q:ZMod N) with
  | error e =>
    cases e <;> simp [hQ,stopFailure] at ret
  | ok u =>
    rw [hQ] at ret
    dsimp only at ret
    by_cases lost : none∈xs
    · simp [lost] at ret
    rw [if_neg lost] at ret
    by_cases cont : content (tapeForm Q r f xs)=1
    · rw [if_pos cont] at ret
      cases a : guardUnit (tapeForm Q r f xs (Fin.last (n+2)):ZMod N) with
      | error e => cases e <;> simp [a,stopFailure] at ret
      | ok uA =>
        rw [a] at ret
        cases h : guardUnit (aeval (point N r Q) (derivative (polynomial (tapeForm Q r f xs)))) with
        | error e => cases e <;> simp [h,stopFailure] at ret
        | ok uD =>
          have same : tapeForm Q r f xs=F := Outcome.row.inj (h ▸ ret)
          subst F
          exact ⟨rfl,unitOfGuard hQ,lost,cont,unitOfGuard a,unitOfGuard h⟩
    · rw [if_neg cont] at ret
      split at ret <;> contradiction

end PhysicalFieldSetup
#print axioms PhysicalFieldSetup.contentInput
#print axioms PhysicalFieldSetup.failuresOnly
#print axioms PhysicalFieldSetup.returned
