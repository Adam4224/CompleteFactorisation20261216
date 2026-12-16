module

public import KalaiCompositeAmbient
public import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section

/-! Astra 6.2. The preprocessing domain supplies an existential
coprime block split. The public driver consumes fresh raw slots in order
and records the immutable raw ID on each retained private row. -/

noncomputable section
namespace KalaiAdaptiveTranscript
open Finset
open scoped Classical

theorem split_after_preprocessing (N : ℕ) (hN : 1 < N) (cop : N.Coprime 6)
    (composite : ¬ N.Prime)
    (noPower : ¬ ∃ b e : ℕ, 1 < b ∧ 1 < e ∧ b ^ e = N) :
    ∃ u v : ℕ, u * v = N ∧ 2 < u ∧ 2 < v ∧ u.Coprime (3 * v) := by
  have noPrimePow : ¬ IsPrimePow N := by
    intro h
    obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff N).mp h
    by_cases h1 : k = 1
    · rw [h1, pow_one] at he
      exact composite (he ▸ hp)
    · exact noPower ⟨p, k, hp.one_lt, by omega, he⟩
  have H (n : ℕ) : 1 < n → n.Coprime 6 → ¬ IsPrimePow n →
      ∃ u v : ℕ, u * v = n ∧ 2 < u ∧ 2 < v ∧ u.Coprime (3 * v) := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => omega
    | prime_pow p k hp hk =>
      intro _ _ hn
      exact (hn ((isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩)).elim
    | coprime a b ha hb hab _ _ =>
      intro _ hc _
      have ca := hc.coprime_dvd_left (dvd_mul_right a b)
      have cb := hc.coprime_dvd_left (dvd_mul_left b a)
      have h2 (m : ℕ) (hm : 1 < m) (hcop : m.Coprime 6) : 2 < m := by
        by_contra! h
        have he : m = 2 := by omega
        subst m
        exact (by decide : ¬(2 : ℕ).Coprime 6) hcop
      exact ⟨a, b, rfl, h2 a ha ca, h2 b hb cb,
        (ca.coprime_dvd_right (by decide : 3 ∣ (6 : ℕ))).mul_right hab⟩
  exact H N hN cop noPrimePow

/-- Each next request observes one completed public response, optionally
retains one row, and consumes exactly one raw slot of the remaining cap. -/
inductive Driver (Obs Row Result : Type*) : ℕ → Type _
  | done {n : ℕ} (result : Result) : Driver Obs Row Result n
  | next {n : ℕ} (keep : Obs → Option Row) (step : Obs → Driver Obs Row Result n) :
      Driver Obs Row Result (n + 1)

structure Log (Obs Row Result : Type*) (n : ℕ) where
  observations : List (Fin n × Obs)
  retained : List (Fin n × Row)
  result : Result

def shift {α : Type*} {n : ℕ} (p : Fin n × α) : Fin (n + 1) × α := (p.1.succ, p.2)

def run {Obs Row Result : Type*} {n : ℕ} (s : Driver Obs Row Result n)
    (observe : Fin n → Obs) : Log Obs Row Result n :=
  match s with
  | .done r => ⟨[], [], r⟩
  | .next keep step =>
    let obs := observe 0
    let L := run (step obs) (fun i => observe i.succ)
    ⟨(0, obs) :: L.observations.map shift,
      ((keep obs).toList.map (fun row => (0, row))) ++ L.retained.map shift, L.result⟩

def Log.visited {Obs Row Result : Type*} {n : ℕ} (L : Log Obs Row Result n) : Finset (Fin n) :=
  (L.observations.map Prod.fst).toFinset

def Log.retainedIDs {Obs Row Result : Type*} {n : ℕ} (L : Log Obs Row Result n) : Finset (Fin n) :=
  (L.retained.map Prod.fst).toFinset

private theorem shift_map {α : Type*} {n : ℕ} (l : List (Fin n × α)) :
    (l.map shift).map Prod.fst = (l.map Prod.fst).map Fin.succ := by
  simp [List.map_map, Function.comp_def, shift]

private theorem not_mem_id_shift {n : ℕ} (l : List (Fin n)) : 0 ∉ l.map Fin.succ := by
  intro h
  obtain ⟨i, _, he⟩ := List.mem_map.mp h
  exact Fin.succ_ne_zero i he

theorem run_ids {Obs Row Result : Type*} {n : ℕ} (s : Driver Obs Row Result n)
    (observe : Fin n → Obs) :
    ((run s observe).observations.map Prod.fst).Nodup ∧
    ((run s observe).retained.map Prod.fst).Nodup ∧ (run s observe).retainedIDs ⊆ (run s observe).visited := by
  induction s with
  | done _ => simp [run, Log.retainedIDs, Log.visited]
  | @next n keep step ih =>
    let obs := observe 0
    let rest := run (step obs) (fun i => observe i.succ)
    have h := ih obs (fun i => observe i.succ)
    have hn : ((rest.observations.map Prod.fst).map Fin.succ).Nodup :=
      h.1.map (Fin.succ_injective _)
    have hr : ((rest.retained.map Prod.fst).map Fin.succ).Nodup :=
      h.2.1.map (Fin.succ_injective _)
    have sub : ∀ i ∈ (rest.retained.map Prod.fst).map Fin.succ,
        i ∈ (rest.observations.map Prod.fst).map Fin.succ := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have hj' : j ∈ rest.retainedIDs := List.mem_toFinset.mpr hj
      exact List.mem_map.mpr ⟨j, List.mem_toFinset.mp (h.2.2 hj'), rfl⟩
    have he : run (.next keep step) observe =
        ⟨(0, obs) :: rest.observations.map shift,
          ((keep obs).toList.map (fun row => (0, row))) ++ rest.retained.map shift, rest.result⟩ := rfl
    rw [he]
    have hobs : (0 :: (rest.observations.map Prod.fst).map Fin.succ).Nodup :=
      List.nodup_cons.mpr ⟨not_mem_id_shift _, hn⟩
    cases hopt : keep obs with
    | none =>
      simp only [hopt, Option.toList_none, List.map_nil, List.nil_append, List.map_cons, shift_map,
        Log.retainedIDs, Log.visited, Finset.subset_iff, List.mem_toFinset]
      exact ⟨hobs, hr, fun i hi => List.mem_cons_of_mem _ (sub i hi)⟩
    | some row =>
      simp only [hopt, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        shift_map, Log.retainedIDs, Log.visited, Finset.subset_iff, List.mem_toFinset]
      exact ⟨hobs, List.nodup_cons.mpr ⟨not_mem_id_shift _, hr⟩, fun i hi =>
        (List.mem_cons.mp hi).elim (fun he => he ▸ List.mem_cons_self)
          (fun hh => List.mem_cons_of_mem _ (sub i hh))⟩

/-- Public IDs can be carried unchanged into the selected dependency.
The embedding comes from the retained raw IDs, with no extra lookup on
private values. -/
def sourceOf {Obs Row Result : Type*} {n : ℕ} (_L : Log Obs Row Result n)
    (selected : Finset (Fin n)) : selected ↪ Fin n :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem source_visited {Obs Row Result : Type*} {n : ℕ} (s : Driver Obs Row Result n)
    (observe : Fin n → Obs) (selected : Finset (Fin n))
    (h : selected ⊆ (run s observe).retainedIDs) :
    ∀ i : selected, sourceOf (run s observe) selected i ∈ (run s observe).visited :=
  fun i => (run_ids s observe).2.2 (h i.property)

def privateFile {Obs Row Result Private : Type*} {n : ℕ}
    (log : Log Obs Row Result n) (root : Fin n → Private) : List (Fin n × Private) :=
  log.retained.map fun r => (r.1, root r.1)

theorem privateFile_record {Obs Row Result Private : Type*} {n : ℕ}
    (log : Log Obs Row Result n) (root : Fin n → Private) {i : Fin n} {r : Private} :
    (i, r) ∈ privateFile log root ↔ i ∈ log.retainedIDs ∧ r = root i := by
  simp only [privateFile, Log.retainedIDs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hm, he⟩
    have hi : p.1 = i := congrArg Prod.fst he
    have hv : root p.1 = r := congrArg Prod.snd he
    exact ⟨⟨p, hm, hi⟩, hv.symm.trans (congrArg root hi)⟩
  · rintro ⟨⟨p, hm, hi⟩, rfl⟩
    exact ⟨p, hm, Prod.ext hi (congrArg root hi)⟩

theorem privateFile_ids {Obs Row Result Private : Type*} {n : ℕ}
    (s : Driver Obs Row Result n) (observe : Fin n → Obs) (root : Fin n → Private) :
    ((privateFile (run s observe) root).map Prod.fst).Nodup := by
  simpa only [privateFile, List.map_map, Function.comp_def] using (run_ids s observe).2.1

def bump {Stream : Type*} [DecidableEq Stream] (s : Stream)
    (p : Stream × ℕ) : Stream × ℕ :=
  (p.1, if p.1 = s then p.2 + 1 else p.2)

private theorem bump_injective {Stream : Type*} [DecidableEq Stream] (s : Stream) :
    Function.Injective (bump s) := by
  intro x y h
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  have he : a = b := congrArg Prod.fst h
  subst b
  have hz := congrArg Prod.snd h
  by_cases ha : a = s
  · simp only [bump, if_pos ha] at hz
    exact Prod.ext rfl (Nat.add_right_cancel hz)
  · simpa only [bump, if_neg ha, Prod.mk.injEq, true_and] using h

/-- Each request uses the next index of its logical stream. The full
sequence of requests may have been chosen from the actual earlier bits. -/
def route {Stream : Type*} [DecidableEq Stream] : List Stream → List (Stream × ℕ)
  | [] => []
  | s :: ss => (s, 0) :: (route ss).map (bump s)

theorem route_fresh {Stream : Type*} [DecidableEq Stream] (requests : List Stream) :
    (route requests).Nodup := by
  induction requests with
  | nil => simp [route]
  | cons s ss ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih.map (bump_injective s)⟩
    intro ht
    obtain ⟨⟨t, k⟩, _, he⟩ := List.mem_map.mp ht
    have heq : t = s := congrArg Prod.fst he
    subst t
    have hk := congrArg Prod.snd he
    simp [bump] at hk

private def unusedTapeEquiv {Key : Type*} (used : Finset Key) (bits : Key → Bool) :
    {t : Key → Bool // ∀ q ∈ used, t q = bits q} ≃ ({q : Key // q ∉ used} → Bool) where
  toFun t q := t.val q.val
  invFun f := ⟨fun q => if h : q ∈ used then bits q else f ⟨q, h⟩,
    fun q h => dif_pos h⟩
  left_inv t := by
    apply Subtype.ext
    funext q
    by_cases h : q ∈ used
    · exact (dif_pos h).trans (t.property q h).symm
    · exact dif_neg h
  right_inv f := by
    funext q
    exact dif_neg q.property

/-- A fixed compatible history on distinct used keys specifies exactly
one bit at each of those keys. All unused coordinates retain their full
finite product population. -/
theorem fair_history_mass {Key : Type*} [Fintype Key] (used : Finset Key) (bits : Key → Bool) :
    (Nat.card {t : Key → Bool // ∀ q ∈ used, t q = bits q} : ℝ) /
      (Nat.card (Key → Bool) : ℝ) = 1 / (2 : ℝ) ^ used.card := by
  rw [Nat.card_congr (unusedTapeEquiv used bits), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hcard : used.card ≤ Fintype.card Key := Finset.card_le_univ _
  have he : (2 : ℝ) ^ Fintype.card Key =
      (2 : ℝ) ^ (Fintype.card Key - used.card) * (2 : ℝ) ^ used.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [he]
  field_simp

section CanonicalTranscript

open KalaiCompositeAmbient KalaiCompositeRow KalaiCompositeHalving
open PublicDependencyLedger SelectedFieldColumns RamifiedTranslation

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

/-- Hidden metadata can be arbitrarily correlated with the completed
private draw. It has no path to the public response. -/
structure PrivateRecord (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] where
  privateClass : Classes u v
  rejectionHistory : List Bool
  spentBits : ℕ

def publicRun {Row Result : Type*} {n : ℕ} (driver : Driver (NormRep u v) Row Result n)
    (start : Classes u v) (tape : Fin n → PrivateRecord u v) :
    Log (NormRep u v) Row Result n :=
  run driver (fun i => canonical (endpointClasses start (fun j => (tape j).privateClass) i))

theorem same_public_transcript {Row Result : Type*} {n : ℕ}
    (driver : Driver (NormRep u v) Row Result n)
    (start : Classes u v) (a b : Fin n → PrivateRecord u v)
    (h : endpointClasses start (fun j => (a j).privateClass) =
      endpointClasses start (fun j => (b j).privateClass)) :
    publicRun driver start a = publicRun driver start b := by
  unfold publicRun
  rw [h]

/-- The tagged public row identifiers keep auxiliary rows out of the
private-slot lookup. -/
def privateRows {Obs Payload Result Aux : Type*} {n : ℕ} (L : Log Obs Payload Result n) :
    Finset (Sum (Fin n) Aux) := L.retainedIDs.map ⟨Sum.inl, Sum.inl_injective⟩

theorem hasSource {Obs Payload Result Aux : Type*} {n : ℕ}
    (L : Log Obs Payload Result n) (rows : Finset (Sum (Fin n) Aux))
    (r : selectedPrivate rows (privateRows L)) :
    ∃ i : Fin n, i ∈ L.retainedIDs ∧ Sum.inl i = r.val := by
  have hr := r.property
  simp only [selectedPrivate, mem_filter] at hr
  exact mem_map.mp hr.2

def taggedSource {Obs Payload Result Aux : Type*} {n : ℕ} (L : Log Obs Payload Result n)
    (rows : Finset (Sum (Fin n) Aux)) : selectedPrivate rows (privateRows L) ↪ Fin n :=
  ⟨fun r => (hasSource L rows r).choose, by
    intro a b he
    apply Subtype.ext
    exact ((hasSource L rows a).choose_spec.2.symm.trans (congrArg Sum.inl he)).trans
      (hasSource L rows b).choose_spec.2⟩

theorem tagged_source_visited {Obs Payload Result Aux : Type*} {n : ℕ}
    (L : Log Obs Payload Result n) (rows : Finset (Sum (Fin n) Aux))
    (h : L.retainedIDs ⊆ L.visited) (r : selectedPrivate rows (privateRows L)) :
    taggedSource L rows r ∈ L.visited :=
  h (hasSource L rows r).choose_spec.1

section ReadyLedger

open PrivateLocalization
variable {FieldIndex Aux B Payload Result : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

/-- All public data needed by the checked plan. Its slot map and visited
set are recovered from the execution log, rather than supplied as new
private information. -/
structure LedgerOutput {n : ℕ} (ends : Fin n → Classes u v) (L : Log (NormRep u v) Payload Result n) where
  ledger : Ledger (u * v) FieldIndex (Sum (Fin n) Aux) B K Atom Probe
  rows : Finset (Sum (Fin n) Aux)
  mark : Sum (Fin n) Aux
  checked : checkSelection ledger rows (privateRows L) mark = true
  setup : ∀ j ∈ ledger.fields, Prepared (ledger.field j)
  usable : ∀ j ∈ ledger.fields, SignedCertificates.Usable (ledger.field j).beta (ledger.field j).f
    (ledger.field j).A (ledger.field j).keep (ledger.field j).probes
  endpointRows : ∀ i : selectedPrivate rows (privateRows L),
    (ledger.value i : A u v) = (canonical (ends (taggedSource L rows i))).norm
  auxiliaryRows : ∀ i ∈ rows, i ∉ privateRows L → (ledger.value i : A u v) = 1

def makePlan {n : ℕ} {ends : Fin n → Classes u v} {L : Log (NormRep u v) Payload Result n}
    (h : L.retainedIDs ⊆ L.visited)
    (out : LedgerOutput (FieldIndex := FieldIndex) (Aux := Aux) (B := B) (K := K)
      (Atom := Atom) (Probe := Probe) ends L) :
    CheckedPlan (FieldIndex := FieldIndex) (Row := Sum (Fin n) Aux) (B := B) (K := K)
      (Atom := Atom) (Probe := Probe) ends :=
  ⟨out.ledger, out.rows, privateRows L, out.mark, out.checked, out.setup, out.usable,
    taggedSource L out.rows, L.visited, tagged_source_visited _ _ h, out.endpointRows, out.auxiliaryRows⟩

def selectorFromDriver {n : ℕ} (driver : Driver (NormRep u v) Payload Result n)
    (detect : ∀ ends : Fin n → Classes u v,
      Option (LedgerOutput (FieldIndex := FieldIndex) (Aux := Aux) (B := B) (K := K)
        (Atom := Atom) (Probe := Probe) ends (run driver (canonical ∘ ends)))) :
    Selector (u := u) (v := v) (ι := Fin n) (FieldIndex := FieldIndex) (Row := Sum (Fin n) Aux)
      (B := B) (K := K) (Atom := Atom) (Probe := Probe) :=
  fun ends => (detect ends).map (makePlan (run_ids driver (canonical ∘ ends)).2.2)

theorem adaptive_guarded_ambient_success {n k : ℕ}
    (hK : KalaiClassLaw.cap (u * v) ≤ 2 ^ k) (cop : u.Coprime (3 * v)) (start : Classes u v)
    (driver : Driver (NormRep u v) Payload Result n)
    (detect : ∀ ends : Fin n → Classes u v,
      Option (LedgerOutput (FieldIndex := FieldIndex) (Aux := Aux) (B := B) (K := K)
        (Atom := Atom) (Probe := Probe) ends (run driver (canonical ∘ ends))))
    (keep : (Fin n → Classes u v) → Prop) :
    let select := selectorFromDriver driver detect
    let eligible := fun t => (select (endpointClasses start t)).isSome ∧ keep (endpointClasses start t)
    let winners := fun t => eligible t ∧ (actual start select t).isSome
    (∀ t d, actual start select t = some d → proper (u * v) d.val) ∧
      eventMass hK eligible / 2 ≤ eventMass hK winners :=
  guarded_ambient_success hK cop start (selectorFromDriver driver detect) keep

end ReadyLedger
end CanonicalTranscript

end KalaiAdaptiveTranscript

#print axioms KalaiAdaptiveTranscript.split_after_preprocessing
#print axioms KalaiAdaptiveTranscript.run_ids
#print axioms KalaiAdaptiveTranscript.source_visited
#print axioms KalaiAdaptiveTranscript.privateFile_record
#print axioms KalaiAdaptiveTranscript.privateFile_ids
#print axioms KalaiAdaptiveTranscript.route_fresh
#print axioms KalaiAdaptiveTranscript.fair_history_mass
#print axioms KalaiAdaptiveTranscript.same_public_transcript
#print axioms KalaiAdaptiveTranscript.selectorFromDriver
#print axioms KalaiAdaptiveTranscript.adaptive_guarded_ambient_success
