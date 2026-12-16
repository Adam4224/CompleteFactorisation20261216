module

public import MainPrivatePostQuota
import all MainPrivateEpochSuccess

@[expose] public section

/-! Astra 6.2. Factor-valued continuation of an actual recorded epoch
with independent post-quota randomness and the original full class array. -/
noncomputable section
namespace MainPrivateEpochProbability
open Finset MainRoutedSchedule MainPrivateScreenReports MainPrivateScreenScan
open MainPrivateCounterReserve MainPrivateQuotaRun MainPrivateStoppedDriver
open MainPrivateStoppedClassLaw MainPrivateJointSign MainPrivateArrayTails
open MainPrivateEpochSuccess MainPrivatePostQuota
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open KalaiAdaptiveTranscript RamifiedTranslation
open scoped Classical BigOperators
open private actual_reserve actual_enough from MainPrivateEpochSuccess
open MainPrivateEpochSuccess (fromShared)
set_option maxRecDepth 16000
set_option maxHeartbeats 2700000
attribute [local irreducible] printedRaw printedCounter

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {FieldIndex Aux B Payload : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

theorem quota {k : ℕ} (hK : cap (u*v)≤2^k) (S : Finset (Reduced (u*v))) (pages : ℕ)
    (tapes : PublicTapes u v Payload) (I : Classes u v)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (space : ((printedCaps (u*v) pages).rows:ℝ)<slotsMean hK S I) :
    let man := printedCaps (u*v) pages
    1-(rowDebit hK S I man.rows+((∑ j,windowDebit hK I j)+launchDebit hK I)+
        physicalEventMass hK (fun t : Fin (printedRaw (u*v))→Classes u v =>
          ¬GoodTape tapes (covered S) (endpointClasses I t) [])) ≤
      physicalEventMass hK (fun t => profitable (recorded (printedRaw (u*v)) man tapes I (endpointClasses I t)).result) := by
  let man := printedCaps (u*v) pages
  let E := Fin (printedRaw (u*v)) → Classes u v
  let lack (t : E) : Prop := count (fromShared I (covered S)) t < man.rows
  let visits (j : Fin 5) (t : E) : Prop := man.visits j < count (fromShared I (prefixClass j)) t
  let launches (t : E) : Prop := man.launches < count (fromShared I launchClass) t
  let badTape (t : E) : Prop := ¬GoodTape tapes (covered S) (endpointClasses I t) []
  let fail (t : E) : Prop := (lack t ∨ ((∃ j,visits j t) ∨ launches t)) ∨ badTape t
  have a := too_few hK (fromShared I (covered S)) man.rows space
  have b (j : Fin 5) : physicalEventMass hK (visits j)≤windowDebit hK I j := too_many hK _ _
  have c : physicalEventMass hK launches≤launchDebit hK I := too_many hK _ _
  have total : physicalEventMass hK fail ≤
      rowDebit hK S I man.rows+((∑ j,windowDebit hK I j)+launchDebit hK I)+physicalEventMass hK badTape := by
    apply (mass_or hK (fun t => lack t ∨ ((∃ j,visits j t) ∨ launches t)) badTape).trans
    apply add_le_add_left
    apply (mass_or hK lack (fun t => (∃ j,visits j t) ∨ launches t)).trans
    exact add_le_add a ((mass_or hK (fun t => ∃ j,visits j t) launches).trans
      (add_le_add ((mass_exists hK visits).trans (sum_le_sum (fun j _ => b j))) c))
  have reach (t : E) (no : ¬fail t) :
      profitable (recorded _ man tapes I (endpointClasses I t)).result := by
    have h := not_or.mp no
    have u := not_or.mp h.1
    have z := not_or.mp u.2
    exact reached_quota man tapes (covered S) bounds I (endpointClasses I t) (not_not.mp h.2)
      (actual_reserve man I t (fun j e => z.1 ⟨j,e⟩) z.2)
      (actual_enough man.rows I (covered S) t u.1)
  exact (sub_le_sub_left total 1).trans ((mass_not hK fail).symm.le.trans (mass_mono hK reach))

def ReplySuccess {N : ℕ} {Cert : Type*} (r : Reply N Cert) : Prop :=
  r.divisor.isSome ∨ r.output.isSome

variable {n : ℕ} {Coins : Type*} [Fintype Coins]

/-- For each fixed pre-quota tape, price the public continuation only
on the logs actually reached with a row quota. A factor before this
transition is already a success. -/
theorem fresh_post (post : Coins → Continuation (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux)
    (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) n)
    (w : Coins→ℝ) (wn : ∀ z,0≤w z) (normalized : (∑ z,w z)=1)
    (caps : Caps) (tapes : PublicTapes u v Payload)
    {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v)) (I : Classes u v)
    (q : ℝ) (up : q≤1)
    (localRate : ∀ t : Fin n→Classes u v,
      let L := recorded n caps tapes I (endpointClasses I t)
      L.result=.rows → q ≤ ∑ z,if ReplySuccess (post z L) then w z else 0) :
    q*physicalEventMass hK (fun t => profitable (recorded n caps tapes I (endpointClasses I t)).result)/2 ≤
      ∑ z,w z*physicalEventMass hK (fun t => (execute (post z) caps tapes I t).isSome) := by
  let E := Fin n → Classes u v
  let L (t : E) := recorded n caps tapes I (endpointClasses I t)
  let ok (z : Coins) (t : E) := ReplySuccess (terminal (post z) (L t))
  have per (t : E) : (if profitable (L t).result then q else 0) ≤ ∑ z, if ok z t then w z else 0 := by
    cases e : (L t).result with
    | rows =>
      have h := localRate t e
      rw [if_pos (show profitable (N:=u*v) .rows from trivial)]
      simpa only [ok,terminal,e] using! h
    | factor d => simpa [ok,terminal,e,ReplySuccess,Reply.divisor,profitable,normalized] using up
    | exhaustion _ => simp [ok,terminal,e,ReplySuccess,Reply.divisor,Reply.output,profitable]
    | invalidNorm => simp [ok,terminal,e,ReplySuccess,Reply.divisor,Reply.output,profitable]
  have inter : q*physicalEventMass hK (fun t => profitable (L t).result) ≤
      ∑ z,w z*physicalEventMass hK (ok z) := by
    unfold physicalEventMass
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro t _
    have h := mul_le_mul_of_nonneg_right (per t) (array_nonneg hK t)
    rw [sum_mul] at h
    have eq (z : Coins) : (if ok z t then w z else 0)*arrayMass hK t =
        w z*(if ok z t then arrayMass hK t else 0) := by
      by_cases v : ok z t <;> simp [v]
    simp_rw [eq] at h
    by_cases v : profitable (L t).result <;> simpa only [v,if_true,if_false,zero_mul,mul_zero] using h
  have half := sum_le_sum (s:=Finset.univ) (fun z _ =>
    mul_le_mul_of_nonneg_left (fixed_shared_reply (post z) caps tapes hK cop I) (wn z))
  have e : (∑ z,w z*physicalEventMass hK (ok z))/2 =
      ∑ z,w z*(physicalEventMass hK (ok z)/2) := by simp only [Finset.sum_div,mul_div_assoc]
  exact ((div_le_div_of_nonneg_right inter (by norm_num)).trans e.le).trans half

end MainPrivateEpochProbability
