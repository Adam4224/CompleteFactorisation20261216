module

public import MainPrivateArrayTails

@[expose] public section

/-! Astra 6.2. The finite-schedule private acquisition, retained
public ledger and final comparison use a single original physical
draw. The numerical/public continuation failure is charged explicitly. -/
noncomputable section
namespace MainPrivateEpochSuccess
open Finset MainRoutedSchedule MainPrivateScreenReports MainPrivateScreenScan
open MainPrivateCounterReserve MainPrivateQuotaRun MainPrivateStoppedDriver
open MainPrivateStoppedClassLaw MainPrivateJointSign MainPrivateArrayTails
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open KalaiAdaptiveTranscript RamifiedTranslation
open scoped Classical BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
attribute [local irreducible] printedRaw printedCounter

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {FieldIndex Aux B Payload : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

def covered (S : Finset (Reduced (u*v))) (c : Classes u v) : Prop :=
  classEquiv.symm c∈S

def prefixClass (j : Fin 5) (c : Classes u v) : Prop :=
  prefixReady (u*v) (canonical c).norm printedOrder j

def launchClass (c : Classes u v) : Prop :=
  allPass (u*v) (canonical c).norm printedOrder

def fromShared (I : Classes u v) (p : Classes u v→Prop) (t : Classes u v) : Prop :=
  p (I*t^2)

private theorem count_shared {n : ℕ} (I : Classes u v) (p : Classes u v→Prop)
    (t : Fin n → Classes u v) :
    count (fromShared I p) t = count p (endpointClasses I t) := rfl

private theorem actual_reserve {n : ℕ} (caps : Caps) (I : Classes u v) (t : Fin n → Classes u v)
    (visits : ∀ j, ¬caps.visits j<count (fromShared I (prefixClass j)) t)
    (launches : ¬caps.launches<count (fromShared I launchClass) t) :
    ArrayReserve caps zeroCounts (endpointClasses I t) := by
  constructor
  · intro j
    simp only [zeroCounts,zero_add,←count_shared]
    exact le_of_not_gt (visits j)
  · simp only [zeroCounts,zero_add,←count_shared]
    exact le_of_not_gt launches

private theorem actual_enough {n : ℕ} (rows : ℕ) (I : Classes u v) (p : Classes u v→Prop)
    (t : Fin n → Classes u v) (enough : ¬count (fromShared I p) t<rows) :
    rows≤count p (endpointClasses I t) := (le_of_not_gt enough).trans_eq (count_shared I p t)

variable (pages : ℕ) (tapes : PublicTapes u v Payload)
variable (solver : CheckedSolver (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
    (K:=K) (Atom:=Atom) (Probe:=Probe) (printedRaw (u*v)))

abbrev Raw := printedRaw (u*v)
abbrev Manager := printedCaps (u*v) pages

/-- Failure of a numerical report or of a requested public
continuation, including the pivot/mark/solver phase after the quota.
The likelihood of this event is an explicit separate input. -/
def publicFailure (S : Finset (Reduced (u*v))) (I : Classes u v)
    (t : Fin (Raw (u:=u) (v:=v)) → Classes u v) : Prop :=
  let ends := endpointClasses I t
  let L := recorded _ (Manager (u:=u) (v:=v) pages) tapes I ends
  ¬GoodTape tapes (covered S) ends [] ∨ (L.result = .rows ∧ (solver L).isNone)

def slotsMean {k : ℕ} (hK : cap (u*v)≤2^k) (S : Finset (Reduced (u*v))) (I : Classes u v) : ℝ :=
  (printedRaw (u*v):ℝ)*singleMass hK (fromShared I (covered S))

def rowDebit {k : ℕ} (hK : cap (u*v)≤2^k) (S : Finset (Reduced (u*v))) (I : Classes u v)
    (rows : ℕ) : ℝ :=
  slotsMean hK S I*(1-singleMass hK (fromShared I (covered S)))/
    (slotsMean hK S I-(rows:ℝ))^2

def windowDebit {k : ℕ} (hK : cap (u*v)≤2^k) (I : Classes u v) (j : Fin 5) : ℝ :=
  (printedRaw (u*v):ℝ)*singleMass hK (fromShared I (prefixClass j))/
    ((printedCounter (u*v) j.val:ℝ)+1)

def launchDebit {k : ℕ} (hK : cap (u*v)≤2^k) (I : Classes u v) : ℝ :=
  (printedRaw (u*v):ℝ)*singleMass hK (fromShared I launchClass)/
    ((printedCounter (u*v) 5:ℝ)+1)

theorem original_slots_mean {k : ℕ} (hK : cap (u*v)≤2^k)
    (S : Finset (Reduced (u*v))) (η : ℝ)
    (fits : ¬MainPhysicalPrivateQuota.misses positive hK S η)
    (I : Classes u v) (good : GoodShared S I) :
    (printedRaw (u*v):ℝ)*Real.exp (-((1077/1375+η)*IntegerInputScales.H (u*v))) ≤
      slotsMean hK S I :=
  mul_le_mul_of_nonneg_left ((stopped_pitch hK S η fits).2 I good) (Nat.cast_nonneg _)

private theorem virtual_reach {k : ℕ} (hK : cap (u*v)≤2^k)
    (S : Finset (Reduced (u*v))) (I : Classes u v)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (space : ((Manager (u:=u) (v:=v) pages).rows:ℝ)<slotsMean hK S I) :
    1 - (rowDebit hK S I (Manager (u:=u) (v:=v) pages).rows
      + ((∑ j,windowDebit hK I j) + launchDebit hK I)
      + physicalEventMass hK (publicFailure pages tapes solver S I))
      ≤ physicalEventMass hK (fun t =>
        (earlyFactor (Manager (u:=u) (v:=v) pages) tapes I t).isSome ∨
          virtualCompleted (Manager (u:=u) (v:=v) pages) tapes solver I t) := by
  let manager := Manager (u:=u) (v:=v) pages
  let E := Fin (Raw (u:=u) (v:=v)) → Classes u v
  let lack (t : E) : Prop := count (fromShared I (covered S)) t < manager.rows
  let visits (j : Fin 5) (t : E) : Prop :=
    manager.visits j < count (fromShared I (prefixClass j)) t
  let launches (t : E) : Prop := manager.launches < count (fromShared I launchClass) t
  let failure (t : E) : Prop := (lack t ∨ ((∃ j,visits j t) ∨ launches t)) ∨ publicFailure pages tapes solver S I t
  have a : physicalEventMass hK lack ≤ rowDebit hK S I manager.rows := too_few hK _ _ space
  have b (j : Fin 5) : physicalEventMass hK (visits j)≤windowDebit hK I j := too_many hK _ _
  have c : physicalEventMass hK launches≤launchDebit hK I := too_many hK _ _
  have join₀ := mass_or hK (fun t => ∃ j,visits j t) launches
  have join₁ := mass_or hK lack (fun t => (∃ j,visits j t) ∨ launches t)
  have join₂ := mass_or hK (fun t => lack t ∨ ((∃ j,visits j t) ∨ launches t))
    (publicFailure pages tapes solver S I)
  have upper : physicalEventMass hK failure ≤
      rowDebit hK S I manager.rows + ((∑ j,windowDebit hK I j) + launchDebit hK I)
        + physicalEventMass hK (publicFailure pages tapes solver S I) := by
    apply join₂.trans
    apply add_le_add_left
    apply join₁.trans
    exact add_le_add a (join₀.trans (add_le_add
      ((mass_exists hK visits).trans (sum_le_sum (fun j _ => b j))) c))
  have enough (t : E) (pass : ¬failure t) :
      (earlyFactor manager tapes I t).isSome ∨ virtualCompleted manager tapes solver I t := by
    have ht : ¬lack t := fun e => pass (Or.inl (Or.inl e))
    have hv (j : Fin 5) : ¬visits j t := fun e => pass (Or.inl (Or.inr (Or.inl ⟨j,e⟩)))
    have hl : ¬launches t := fun e => pass (Or.inl (Or.inr (Or.inr e)))
    have hr : ¬publicFailure pages tapes solver S I t := fun e => pass (Or.inr e)
    let ends := endpointClasses I t
    have pieces := not_or.mp hr
    have goodTape := not_not.mp pieces.1
    have budget := actual_reserve manager I t hv hl
    have leaves := reached_quota manager tapes (covered S) bounds I ends goodTape budget
      (actual_enough manager.rows I (covered S) t ht)
    let L := recorded _ manager tapes I ends
    have rowNot := pieces.2
    have result : profitable L.result := leaves
    change (early L.result).isSome ∨ (checked solver L).isSome
    cases e : L.result with
    | rows =>
      right
      unfold checked
      simp only [e]
      cases r : solver L with
      | some _ => rfl
      | none => exact (rowNot ⟨e,by change (solver L).isNone=true; simp [r]⟩).elim
    | factor _ => left; simp [early,e]
    | exhaustion _ => rw [e] at result; exact False.elim result
    | invalidNorm => rw [e] at result; exact False.elim result
  calc
    _ ≤ 1-physicalEventMass hK failure := sub_le_sub_left upper _
    _ = physicalEventMass hK (fun t => ¬failure t) := (mass_not hK failure).symm
    _ ≤ _ := mass_mono hK enough

theorem printed_epoch_success {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v))
    (S : Finset (Reduced (u*v))) (η δ : ℝ) (nonneg : 0≤1-δ)
    (fits : ¬MainPhysicalPrivateQuota.misses positive hK S η)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (space : ∀ I,GoodShared S I →
      ((Manager (u:=u) (v:=v) pages).rows:ℝ)<slotsMean hK S I)
    (debit : ∀ I,GoodShared S I →
      rowDebit hK S I (Manager (u:=u) (v:=v) pages).rows
        + ((∑ j,windowDebit hK I j)+launchDebit hK I)
        + physicalEventMass hK (publicFailure pages tapes solver S I) ≤ δ) :
    Real.exp (-(η*IntegerInputScales.H (u*v)))*(1-δ)/2 ≤
      physicalEventMass hK (fun t : Fin (Raw (u:=u) (v:=v)+1)→Classes u v =>
        (verified (Manager (u:=u) (v:=v) pages) tapes solver (t 0) (fun i=>t i.succ)).isSome) :=
  original_success _ tapes solver hK cop S η (1-δ) nonneg fits (fun I g =>
    (sub_le_sub_left (debit I g) _).trans (virtual_reach pages tapes solver hK S I bounds (space I g)))

end MainPrivateEpochSuccess
