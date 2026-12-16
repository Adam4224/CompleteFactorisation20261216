module

public import LateMainSourceNorm
public import NativeLateMainJointLaw
public import MainExecutedCoefficientSupport

@[expose] public section

/-! Astra 6.2. The actual finite late coefficient tape is bounded and
has the correct length, even when a coordinate exhausts its retries. -/
noncomputable section
namespace LateMainSourceWordSupport
open Finset Filter FifthWindowCase FifthIncoming
open FiniteGaussianCost (points radius)
open MainExecutedCoefficientSupport (Allowed)
open NativeLateMainSchedule (sigma)
open NativeLateMainJointLaw (law Tape accepted)
open NativeLateMainRootTape (sigmaPos)
open LateMainSourceNorm (Supported)
open OriginalFiniteCoefficientLaw
open OriginalFieldLaw FiniteExpectation
open scoped Classical Topology
open OriginalFiniteCoefficientLaw (choices push empty)
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000

theorem word {σ j : ℕ} (sp : 0<σ) (jp : 0<j) (d : ℕ) {xs : List (Option ℤ)}
    (hx : xs∈(vectors σ j sp jp d).support) :
    xs.length=d ∧ ∀z∈xs,Allowed (radius σ j) z := by
  induction d generalizing xs with
  | zero =>
    have e : xs=[] := by simpa only [vectors,empty,mem_singleton] using hx
    subst xs
    simp
  | succ d ih =>
    rw [vectors,push] at hx
    letI : DecidableEq (List (Option ℤ)) := Classical.decEq _
    obtain ⟨⟨z,zs⟩,member,rfl⟩:=mem_image.mp hx
    obtain ⟨head,tail⟩:=mem_sigma.mp member
    have h : Allowed (radius σ j) z := by
      cases z with
      | none => trivial
      | some a =>
        have ha : a∈points σ j := by simpa only [coordinate,choices,mem_insert,Option.some_ne_none,
          false_or,mem_image,Option.some.injEq,exists_eq_right] using head
        obtain ⟨lo,hi⟩:=mem_Icc.mp ha
        change a.natAbs≤radius σ j
        omega
    have t := ih tail
    exact ⟨by simp only [List.length_cons,t.1],fun a ma=>
      (List.mem_cons.mp ma).elim (fun e=>e ▸ h) (fun e=>t.2 a e)⟩

theorem fromWord {k N d : ℕ} (large : 64≤N.size) {xs : List (Option ℤ)}
    (hx : xs∈(vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) d).support) :
    xs.length=d ∧ Supported k N xs := by
  obtain ⟨len,co⟩ := word (sigmaPos k large) ((by decide : 0<64).trans_le large) d hx
  refine ⟨len,?_⟩
  intro i
  unfold drawCoordinate
  cases e : xs[i]? with
  | none => simp
  | some z =>
    have b := co z (List.mem_of_getElem? e)
    cases z with
    | none => simp
    | some a => exact b

theorem joint {k N d m : ℕ} (large : 64≤N.size) (env : 0<envSize m)
    {z : Tape} (hz : z∈(law k N m d large env).support) :
    z.2.length=d ∧ Supported k N z.2 :=
  fromWord large (mem_sigma.mp hz).2

theorem setup {k N n m : ℕ} [NeZero N] (large : 64≤N.size) (env : 0<envSize m)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) {z : Tape}
    (hz : z∈(conditioned (law k N m (n+2) large env) (accepted (N:=N) f)).support) :
    z.2.length=n+2 ∧ Supported k N z.2 :=
  joint large env (PhysicalPrimeSetupTransfer.supported _ _ hz)

end LateMainSourceWordSupport
set_option linter.hashCommand false in
#print axioms LateMainSourceWordSupport.setup
