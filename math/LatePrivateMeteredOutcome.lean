module

public import LatePrivateFloorMeter
public import LatePrivateDescendantMeter
public import LatePrivateFloorSearch

@[expose] public section

/-! Astra 6.2. The smooth-part stage may hand the private descent any
checked factor list for a reduced positive norm up to N. On each such
reached state the arithmetic implementation has the same full outcome
law as the stopped native descent and carries its explicit work bound. -/
noncomputable section
namespace LatePrivateMeteredOutcome

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open MainRoutedSchedule (route)
open NativeLateMainJointLaw (Tape law)
open MainPrivateScreenReports (State)
open LatePrivatePhysicalSearch (Coins Addresses)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainParentChildIncidences (tapeForm)
open LateInternalRecursiveMachine (legal)
open LateInternalGeometry (lower)
open LateInternalChargedWork (localWork poly)
open LateInternalRecursiveMachine (keyAt)
open scoped Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 9700000

theorem actual {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀{n : ℕ} {B₂ : Polynomial (ZMod 2)}
      (A : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N))
      (z : Tape),z∈(law k N (M N) (n+2) large env).support →
    ∀{a : ℕ} (st : State a) (bad : ℤ), a≤N →
    let f := A.form z.1.1 z.1.2
    let T := Addresses k N z.1.1 z.1.2 st.factors
    let run := LatePrivateFloorMeter.execute k N n z.1.1 z.1.2 f z.2 bad C d st.factors
    (∀ t : T,(run t).1≤exp ((1921/2000:ℝ)*H N)) ∧
    ∀test : Outcome N (List ((ℕ×ℕ)×Word))→Prop,
    Nat.card {b : T // test (run b).2} =
      Nat.card {b : T // test (LatePrivatePhysicalSearch.physicalRun k N n z.1.1 z.1.2 f z.2 bad st.factors b)} := by
  filter_upwards [LatePrivateFloorMeter.state late C d,LatePrivateFloorSearch.original late] with N work mass
  intro n B₂ A large env z hz a st bad ha f T run
  refine ⟨fun t=>work f z.2 bad st t ha,?_⟩
  intro test
  have same (t : T) : (run t).2=LatePrivateFloorSearch.run k N n z.1.1 z.1.2 f z.2 bad st.factors t :=
    LatePrivateFloorMeter.result k N n z.1.1 z.1.2 f z.2 bad C d st.factors t
  exact (Nat.card_congr ((Equiv.refl T).subtypeEquiv (fun t=>by rw [Equiv.refl_apply,same t]))).trans
    (mass A large env z hz st bad test)

end LatePrivateMeteredOutcome
set_option linter.hashCommand false in
#print axioms LatePrivateMeteredOutcome.actual
