module

public import BitXStop
public import BitDemandTransfer
public import BitConcreteSchedule

@[expose] public section

/-! The X → Y → Z interface. All events use a single execution, word
and body allowance. No dependency on the large analytic port. -/
namespace BitXInterface
open BitXStop BitEpochCostCutoff BitEpochCostBudget BitEpochCostExpansion
open BitFactoringProgram PrintedDovetailRound FairStoppedSuffix.Reader
open IntegerInputScales Filter Real BitInput

variable {N : ℕ} {σ : Type}

/-- State and instruction semantics are shared by the two bounds.
The extra and mount parameters price the simulation in bit operations. -/
structure Invocation (N : ℕ) where
  State : Type
  next : State → BitEpochCostCutoff.Instruction State (Factor N)
  unit : UnitBody next
  entry : State
  limit : ℕ
  mount : ℕ
  extra : ℕ

namespace Invocation

def epoch (e : Invocation N) :=
  chargedEpoch e.next e.limit e.limit e.mount e.extra e.entry

def account (e : Invocation N) (w : List Bool) := bill e.next e.entry e.limit w

/-- X supplies an execution trace with this exact answer and remainder. -/
def Completes (e : Invocation N) (w : List Bool) (a : Option (Factor N))
    (tail : List Bool) (tr : List (Option Bool)) : Prop :=
  BitXStop.Path e.next e.entry tr a ∧ w = coins tr ++ tail

theorem measured {e : Invocation N} {w : List Bool} {a : Option (Factor N)}
    {tail : List Bool} {tr : List (Option Bool)} (h : e.Completes w a tail tr) :
    e.account w =
      ⟨min e.limit tr.length,(coins (tr.take e.limit)).length,
        if tr.length ≤ e.limit then a else none⟩ ∧
    w.drop (e.account w).draws = coins (tr.drop e.limit) ++ tail := by
  rcases h with ⟨path,rfl⟩
  exact path.same_word _ _

/-- Y needs the bound only on the credited paths. -/
def Covers (e : Invocation N) (L : ℕ) (credit : List Bool → ℝ) : Prop :=
  ∀ w : List Bool, w.length = L → 0 < credit w →
    ∃ d tail tr, e.Completes w (some d) tail tr ∧ tr.length ≤ e.limit

theorem preserves {e : Invocation N} {L : ℕ} {credit : List Bool → ℝ}
    (h : e.Covers L credit) (space : e.limit ≤ L)
    (bounded : ∀ w : List Bool, w.length = L → credit w ≤ 1) :
    uniform L credit ≤ 1 - e.epoch.fail := by
  rw [epoch, (charge_law _ _ _ _ _ L _ space).2]
  apply FairCursorLaw.uniform_mono
  intro w hw
  change credit w ≤ if (e.account w).result.isSome then (1:ℝ) else 0
  by_cases win : 0 < credit w
  · obtain ⟨d,tail,tr,done,ok⟩ := h w hw win
    rw [(measured done).1,ite_eq_left ok]
    exact bounded w hw
  · split <;> linarith

theorem price_cap (e : Invocation N) :
    e.epoch.ticks ≤ (e.mount:ℝ) + ((e.extra:ℝ)+1)*((e.limit:ℝ)+1) := by
  rw [epoch,(charge_law _ _ _ _ _ e.limit _ le_rfl).1]
  gcongr
  have h : BitEpochCostClock.expectedWork e.next e.entry e.limit e.limit e.limit ≤
      uniform e.limit (fun _ => (e.limit:ℝ)) := by
    apply FairCursorLaw.uniform_mono
    intro w _
    rw [run_trace]
    exact Nat.cast_le.mpr (within _ _).2
  rwa [uniform_const] at h

/-- Finite common-word witnesses for the next stage. -/
def Retains (e : Invocation N) (p : ℝ) : Prop :=
  ∃ L credit, e.limit ≤ L ∧ e.Covers L credit ∧
    (∀ w : List Bool, w.length = L → credit w ≤ 1) ∧ p ≤ uniform L credit

theorem Retains.floor {e : Invocation N} {p : ℝ} (h : e.Retains p) :
    p ≤ 1 - e.epoch.fail := by
  obtain ⟨L,c,space,covers,small,hp⟩ := h
  exact hp.trans (preserves covers space small)

end Invocation

def attempts (r : (N k : ℕ) → Invocation N) : Attempts := fun N k => (r N k).epoch

/- The finite obligations needed at a fixed schedule. For a nonadmissible
input only preliminary wins need be credited. -/
open scoped Classical in
theorem to_price (r : (N k : ℕ) → Invocation N)
    {k : ℕ} {c η keep : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (hp : 0 < keep)
    (wins : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      (r N k).Retains (if admissible N then keep / (MainPrivateGenusLimit.squareMapCard N:ℝ)
                        else 3/4))
    (cost : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      ((r N k).mount:ℝ) + (((r N k).extra:ℝ)+1)*(((r N k).limit:ℝ)+1) ≤ exp (c*H N)) :
    BitScheduleLimsup.CompositePrice (attempts r) k (c+2*η) := by
  apply BitConcreteSchedule.price (attempts r) hc hη hp
  · filter_upwards [wins] with N good
    intro hN ha
    simpa only [attempts,ite_eq_left ha] using (good hN).floor
  · filter_upwards [wins] with N good
    intro hN ha
    have h := (good hN).floor
    rw [ite_eq_right ha] at h
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 3/4) h
  · filter_upwards [cost] with N cap
    exact fun hN => (r N k).price_cap.trans (cap hN)

end BitXInterface

#print axioms BitXInterface.to_price
