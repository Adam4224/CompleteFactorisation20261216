module

public import MainPrivateStoppedClassLaw
public import MainPrivateObservedLedger

@[expose] public section

/-! Astra 6.2. The physical law on a shared class and its private
proposals is the product of the exact completed Kalai laws. The
public finite trace determines the eligibility of the final comparison. -/
noncomputable section
namespace MainPrivateJointSign
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalFilter KalaiPhysicalPrivateRow KalaiAdaptiveTranscript
open MainPrivateStoppedDriver MainPrivateObservedLedger MainPrivateStoppedClassLaw
open RamifiedTranslation
open scoped Classical BigOperators
set_option maxRecDepth 15500
set_option maxHeartbeats 2600000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

private def split {α : Type*} (n : ℕ) : (Fin (n+1) → α) ≃ α × (Fin n → α) where
  toFun t := (t 0,fun i => t i.succ)
  invFun pair := @Fin.cons n (fun _ => α) pair.1 pair.2
  left_inv t := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  right_inv pair := by
    apply Prod.ext
    · exact @Fin.cons_zero n (fun _ => α) pair.1 pair.2
    · funext i
      exact @Fin.cons_succ n (fun _ => α) pair.1 pair.2 i

def pointWeight {k : ℕ} (hK : cap (u*v)≤2^k) (c : Classes u v) : ℝ :=
  ∑' j : ℕ,(1-physicalAcceptMass hK)^j*physicalPairMass hK (classEquiv.symm c)

theorem pointWeight_nonneg {k : ℕ} (hK : cap (u*v)≤2^k) (c : Classes u v) :
    0≤pointWeight hK c := by
  unfold pointWeight
  rw [(completed_physical_pair positive hK _).tsum_eq]
  positivity

theorem array_nonneg {ι : Type*} [Fintype ι] {k : ℕ} (hK : cap (u*v)≤2^k)
    (t : ι → Classes u v) : 0≤arrayMass hK t := by
  rw [physical_array_uniform]
  positivity

theorem original_joint {n k : ℕ} (hK : cap (u*v)≤2^k)
    (event : Classes u v → (Fin n→Classes u v) → Prop) :
    physicalEventMass hK (fun t : Fin (n+1)→Classes u v => event (t 0) (fun i=>t i.succ)) =
      ∑ c : Classes u v,pointWeight hK c*physicalEventMass hK (event c) := by
  unfold physicalEventMass
  let w (p : Classes u v × (Fin n → Classes u v)) :=
    if event p.1 p.2 then pointWeight hK p.1*arrayMass hK p.2 else 0
  have e := Fintype.sum_equiv (split (α:=Classes u v) n)
    (fun t => if (fun t : Fin (n+1) → Classes u v => event (t 0) (fun i => t i.succ)) t
      then arrayMass hK t else 0) w
  have e' := e (by
    intro t
    simp only [w,split,Equiv.coe_fn_mk]
    apply ite_congr rfl
    · intro _
      exact Fin.prod_univ_succ _
    · intro _
      rfl)
  calc
    _ = ∑ p, w p := by
      refine Eq.trans (Finset.sum_congr (by ext x; simp only [mem_univ]) (fun _ _ => rfl)) e'
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      rw [mul_sum]
      apply sum_congr (by ext x; simp only [mem_univ])
      intro t _
      change (if event c t then pointWeight hK c*arrayMass hK t else 0) =
        pointWeight hK c*(if event c t then arrayMass hK t else 0)
      by_cases h : event c t <;> simp [h]

theorem mass_nonneg {ι : Type*} [Fintype ι] {k : ℕ}
    (hK : cap (u*v)≤2^k) (A : (ι → Classes u v) → Prop) : 0≤physicalEventMass hK A := by
  unfold physicalEventMass
  exact sum_nonneg (fun t _ => by by_cases h : A t <;> simp [h,array_nonneg hK t])

theorem mass_disjoint {ι : Type*} [Fintype ι] {k : ℕ}
    (hK : cap (u*v)≤2^k) (A B : (ι→Classes u v)→Prop)
    (apart : ∀ t,A t → B t → False) :
    physicalEventMass hK (fun t => A t ∨ B t)=physicalEventMass hK A+physicalEventMass hK B := by
  unfold physicalEventMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases ha : A t
  · simp [ha,show ¬B t from apart t ha]
  · simp [ha]

theorem mass_mono {ι : Type*} [Fintype ι] {k : ℕ}
    (hK : cap (u*v)≤2^k) {A B : (ι→Classes u v)→Prop} (into : ∀ t,A t → B t) :
    physicalEventMass hK A≤physicalEventMass hK B := by
  unfold physicalEventMass
  apply sum_le_sum
  intro t _
  by_cases ha : A t
  · simp [ha,into t ha]
  · by_cases hb : B t <;> simp [ha,hb,array_nonneg hK t]

private theorem original_good {n k : ℕ} (hK : cap (u*v)≤2^k) (G : Classes u v → Prop)
    (event : Classes u v → (Fin n→Classes u v) → Prop) (q : ℝ)
    (lower : ∀ I,G I → q≤physicalEventMass hK (event I)) :
    q*singleMass hK G ≤
      physicalEventMass hK (fun t : Fin (n+1)→Classes u v => event (t 0) (fun i=>t i.succ)) := by
  rw [original_joint hK event]
  unfold singleMass
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  by_cases h : G c
  · simp only [h,if_true]
    change q*pointWeight hK c ≤ _
    rw [mul_comm q]
    exact mul_le_mul_of_nonneg_left (lower c h) (pointWeight_nonneg hK _)
  · simp only [h,if_false,mul_zero]
    exact mul_nonneg (pointWeight_nonneg hK _) (mass_nonneg hK _)

variable {FieldIndex Aux B Payload : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

abbrev PublicLog (u v n : ℕ) [Fact (2<u)] [Fact (2<v)] (Payload : Type*) :=
  Log (NormRep u v) Payload (Halt (u*v)) n

abbrev CheckedSolver (n : ℕ) :=
  ∀ L : PublicLog u v n Payload,
    Option (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K)
      (Atom:=Atom) (Probe:=Probe) L)

def early {N : ℕ} : Halt N → Option {d : ℕ // proper N d}
  | .factor d => some d
  | _ => none

def checked (solver : CheckedSolver (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
    (K:=K) (Atom:=Atom) (Probe:=Probe) n) (L : PublicLog u v n Payload) :
    Option (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom)
      (Probe:=Probe) L) :=
  match L.result with
  | .rows => solver L
  | _ => none

variable (caps : MainPrivateScreenScan.Caps) (tapes : PublicTapes u v Payload)
variable {n : ℕ}
variable (solver : CheckedSolver (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
    (K:=K) (Atom:=Atom) (Probe:=Probe) n)

def earlyFactor (I : Classes u v) (t : Fin n→Classes u v) :
    Option {d : ℕ // proper (u*v) d} :=
  early (recorded n caps tapes I (endpointClasses I t)).result

def virtualCompleted (I : Classes u v) (t : Fin n→Classes u v) : Prop :=
  (checked solver (recorded n caps tapes I (endpointClasses I t))).isSome

def verified (I : Classes u v) (t : Fin n→Classes u v) :
    Option {d : ℕ // proper (u*v) d} :=
  match earlyFactor caps tapes I t with
  | some d => some d
  | none => actual I (exactObservedSelector (start n caps tapes I) (checked solver)) t

private theorem disjoint (I : Classes u v) (t : Fin n→Classes u v)
    (h : (earlyFactor caps tapes I t).isSome) (h' : virtualCompleted caps tapes solver I t) :
    False := by
  unfold earlyFactor at h
  unfold virtualCompleted checked at h'
  split at h' <;> simp_all [early]

theorem fixed_shared {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v)) (I : Classes u v) :
    physicalEventMass hK
      (fun t => (earlyFactor caps tapes I t).isSome ∨ virtualCompleted caps tapes solver I t)/2 ≤
      physicalEventMass hK (fun t => (verified caps tapes solver I t).isSome) := by
  let cut := start n caps tapes I
  let select := exactObservedSelector cut (checked solver)
  let E (t : Fin n → Classes u v) : Prop := (earlyFactor caps tapes I t).isSome
  let C (t : Fin n → Classes u v) : Prop := virtualCompleted caps tapes solver I t
  let W (t : Fin n → Classes u v) : Prop := C t ∧ (actual I select t).isSome
  have c_eq (t : Fin n → Classes u v) :
      C t ↔ (select (endpointClasses I t)).isSome := by
    dsimp only [C,virtualCompleted,select,exactObservedSelector,selectorFromDriver,recorded,cut]
    cases checked solver (run (start n caps tapes I) (canonical ∘ endpointClasses I t)) <;> rfl
  have hc : physicalEventMass hK C/2≤physicalEventMass hK W := by
    have H := (adaptive_physical_success hK cop I cut
      (fun ends => (checked solver (run cut (canonical ∘ ends))).map (fromObserved cut ends))
      (fun _ => True)).2
    let yes (t : Fin n → Classes u v) : Prop := (select (endpointClasses I t)).isSome ∧ True
    have before : physicalEventMass hK C≤physicalEventMass hK yes :=
      mass_mono hK (fun t h => ⟨(c_eq t).mp h,trivial⟩)
    have after : physicalEventMass hK (fun t => yes t ∧ (actual I select t).isSome)≤physicalEventMass hK W :=
      mass_mono hK (fun t h => ⟨(c_eq t).mpr h.1.1,h.2⟩)
    exact ((div_le_div_of_nonneg_right before (by norm_num)).trans H).trans after
  have into (t : Fin n→Classes u v) (h : E t ∨ W t) :
      (verified caps tapes solver I t).isSome := by
    unfold verified
    cases e : earlyFactor caps tapes I t with
    | some d => rfl
    | none =>
      rcases h with e0|w
      · simp [E,e] at e0
      · exact w.2
  calc
    _ = (physicalEventMass hK E+physicalEventMass hK C)/2 := by
      rw [mass_disjoint hK E C (disjoint caps tapes solver I)]
    _ ≤ physicalEventMass hK E+physicalEventMass hK W := by
      linarith only [hc,mass_nonneg hK E]
    _ = physicalEventMass hK (fun t => E t ∨ W t) := by
      rw [mass_disjoint hK E W (fun t e w => disjoint caps tapes solver I t e w.1)]
    _ ≤ _ := mass_mono hK into

theorem original_success {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v))
    (S : Finset (Reduced (u*v))) (η q : ℝ) (nonneg : 0≤q)
    (fits : ¬MainPhysicalPrivateQuota.misses positive hK S η)
    (reach : ∀ I,GoodShared S I →
      q≤physicalEventMass hK
        (fun t => (earlyFactor caps tapes I t).isSome ∨ virtualCompleted caps tapes solver I t)) :
    Real.exp (-(η*IntegerInputScales.H (u*v)))*q/2 ≤
      physicalEventMass hK (fun t : Fin (n+1)→Classes u v =>
        (verified caps tapes solver (t 0) (fun i => t i.succ)).isSome) := by
  have half : 0≤q/2 := by positivity
  have out := original_good hK (GoodShared S)
    (fun I t => (verified caps tapes solver I t).isSome) (q/2)
    (fun I good => (div_le_div_of_nonneg_right (reach I good) (by norm_num)).trans
      (fixed_shared caps tapes solver hK cop I))
  rw [mul_comm (q/2)] at out
  calc
    _ = Real.exp (-(η*IntegerInputScales.H (u*v)))*(q/2) := by ring
    _ ≤ singleMass hK (GoodShared S)*(q/2) :=
      mul_le_mul_of_nonneg_right (stopped_pitch hK S η fits).1 half
    _ ≤ _ := out

theorem verified_sound (I : Classes u v) (t : Fin n→Classes u v)
    {d : {d : ℕ // proper (u*v) d}} (_ : verified caps tapes solver I t = some d) :
    proper (u*v) d.val := d.property

end MainPrivateJointSign
