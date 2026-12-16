module

public import KalaiCompositeRow

@[expose] public section

/-! Astra 6.2. The all-input private-row comparison on the original
independent class array, with certified public input and early gcd exits. -/

noncomputable section
namespace KalaiCompositeAmbient
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open scoped Classical BigOperators

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

def endpointClasses {ι : Type*} (start : Classes u v) (t : ι → Classes u v) : ι → Classes u v :=
  fun i => start * (t i) ^ 2

def endpointFibre {ι : Type*} (start : Classes u v) (ends : ι → Classes u v) :=
  {t : ι → Classes u v // endpointClasses start t = ends}

private instance endpointFintype {ι : Type*} [Fintype ι] (start : Classes u v) (ends : ι → Classes u v) :
    Fintype (endpointFibre start ends) := by
  unfold endpointFibre
  infer_instance

def fibreEquiv {ι : Type*} (start : Classes u v) (ends : ι → Classes u v) :
    endpointFibre start ends ≃ RawFibre (canonical start) (canonical ∘ ends) where
  toFun t i := ⟨t.val i, by
    have h := congrFun t.property i
    change start * (t.val i) ^ 2 = ends i at h
    change (canonical start).classOf * (t.val i) ^ 2 = (canonical (ends i)).classOf
    simpa only [canonical_represents] using h⟩
  invFun t := ⟨fun i => (t i).val, by
    funext i
    have h := (t i).property
    change (canonical start).classOf * (t i).val ^ 2 = (canonical (ends i)).classOf at h
    simpa only [endpointClasses, canonical_represents] using h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance rawFintype {ι : Type*} [Fintype ι] (start : Classes u v) (ends : ι → Classes u v) :
    Fintype (RawFibre (canonical start) (canonical ∘ ends)) :=
  Fintype.ofEquiv _ (fibreEquiv start ends)

section PublicPlan

variable {ι FieldIndex Row B : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

abbrev Selector := (ends : ι → Classes u v) →
  Option (CheckedPlan (FieldIndex := FieldIndex) (Row := Row) (B := B) (K := K) (Atom := Atom)
    (Probe := Probe) ends)

def actual (start : Classes u v)
    (select : Selector (u := u) (v := v) (ι := ι) (FieldIndex := FieldIndex) (Row := Row)
      (B := B) (K := K) (Atom := Atom) (Probe := Probe))
    (t : ι → Classes u v) : Option {d : ℕ // proper (u * v) d} :=
  match select (endpointClasses start t) with
  | none => none
  | some P => fibreResult P start (fibreEquiv start (endpointClasses start t) ⟨t, rfl⟩)

private theorem actual_trace (start : Classes u v)
    (select : Selector (u := u) (v := v) (ι := ι) (FieldIndex := FieldIndex) (Row := Row)
      (B := B) (K := K) (Atom := Atom) (Probe := Probe))
    {ends : ι → Classes u v} {P : CheckedPlan ends} (hp : select ends = some P)
    (t : endpointFibre start ends) :
    actual start select t.val = fibreResult P start (fibreEquiv start ends t) := by
  obtain ⟨raw, he⟩ := t
  subst ends
  simp only [actual, hp]

def count {Ω : Type*} [Fintype Ω] (event : Ω → Prop) :=
  ((univ : Finset Ω).filter event).card

private theorem count_congr {Ω : Type*} [Fintype Ω] {a b : Ω → Prop}
    (h : ∀ t, a t ↔ b t) : count a = count b :=
  congrArg Finset.card (filter_congr (fun t _ => h t))

private theorem count_equiv {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] (e : Ω ≃ Ξ)
    (a : Ω → Prop) (b : Ξ → Prop) (h : ∀ t, a t ↔ b (e t)) :
    count a = count b := by
  apply card_bij (fun t _ => e t)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (h t).mp (mem_filter.mp ht).2⟩
  · intro t _ s _ he
    exact e.injective he
  · intro t ht
    refine ⟨e.symm t, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply t⟩
    apply (h (e.symm t)).mpr
    simpa using (mem_filter.mp ht).2

private theorem count_by_endpoint [Fintype ι] (start : Classes u v)
    (event : (ι → Classes u v) → Prop) :
    count event = ∑ ends ∈ (univ : Finset (ι → Classes u v)).image (endpointClasses start),
      count (fun t : endpointFibre start ends => event t.val) := by
  unfold count
  calc
    _ = ∑ ends ∈ (univ : Finset (ι → Classes u v)).image (endpointClasses start),
        (((univ : Finset (ι → Classes u v)).filter event).filter
          fun t => endpointClasses start t = ends).card :=
      card_eq_sum_card_fiberwise fun t _ => mem_image_of_mem _ (mem_univ t)
    _ = _ := by
      apply sum_congr rfl
      intro ends _
      apply card_bij
        (fun t ht => (⟨t, (mem_filter.mp ht).2⟩ : endpointFibre start ends))
      · intro t ht
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp ht).1).2⟩
      · intro t _ s _ he
        exact congrArg Subtype.val he
      · intro t ht
        exact ⟨t.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩,
          t.property⟩, Subtype.ext rfl⟩

theorem guarded_count [Fintype ι] (cop : u.Coprime (3 * v)) (start : Classes u v)
    (select : Selector (u := u) (v := v) (ι := ι) (FieldIndex := FieldIndex) (Row := Row)
      (B := B) (K := K) (Atom := Atom) (Probe := Probe))
    (keep : (ι → Classes u v) → Prop) :
    let eligible := fun t => (select (endpointClasses start t)).isSome ∧ keep (endpointClasses start t)
    let winners := fun t => eligible t ∧ (actual start select t).isSome
    count eligible ≤ 2 * count winners := by
  let eligible := fun t => (select (endpointClasses start t)).isSome ∧ keep (endpointClasses start t)
  let winners := fun t => eligible t ∧ (actual start select t).isSome
  change count eligible ≤ 2 * count winners
  rw [count_by_endpoint start eligible, count_by_endpoint start winners, mul_sum]
  apply sum_le_sum
  intro ends _
  by_cases h : (select ends).isSome ∧ keep ends
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp h.1
    have hel (t : endpointFibre start ends) : eligible t.val := by
      change (select (endpointClasses start t.val)).isSome ∧ keep (endpointClasses start t.val)
      rw [t.property]
      exact h
    have he : count (fun t : endpointFibre start ends => eligible t.val) =
        Fintype.card (RawFibre (canonical start) (canonical ∘ ends)) := by
      rw [count_equiv (fibreEquiv start ends) _ (fun _ => True)
        (fun t => iff_true_intro (hel t))]
      simp [count]
    have hw : count (fun t : endpointFibre start ends => winners t.val) =
        count (fun t => (fibreResult P start t).isSome) := by
      apply count_equiv (fibreEquiv start ends)
      intro t
      change (eligible t.val ∧ (actual start select t.val).isSome) ↔
        (fibreResult P start (fibreEquiv start ends t)).isSome = true
      rw [actual_trace start select hP t]
      exact ⟨And.right, fun ht => ⟨hel t, ht⟩⟩
    rw [he, hw]
    convert checked_fibre_half P start cop using 1
    unfold count
    apply congrArg (fun s : Finset (RawFibre (canonical start) (canonical ∘ ends)) => 2 * s.card)
    exact filter_congr_decidable _ _ _
  · have he : count (fun t : endpointFibre start ends => eligible t.val) = 0 := by
      rw [count_congr (b := fun _ => False) (fun t => iff_false_intro (by
        change ¬((select (endpointClasses start t.val)).isSome ∧ keep (endpointClasses start t.val))
        rw [t.property]
        exact h))]
      simp [count]
    rw [he]
    exact Nat.zero_le _

end PublicPlan

section Probability

variable {ι FieldIndex Row B : Type*} {K Atom Probe : FieldIndex → Type*}
variable [Fintype ι] [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

def exactArrayMass {k : ℕ} (hK : cap (u * v) ≤ 2 ^ k)
    (t : ι → Classes u v) : ℝ :=
  ∏ i, (∑' j : ℕ, (1 - proposalSuccess k hK) ^ j * pairMass k hK (classEquiv.symm (t i)))

theorem exact_array_mass {k : ℕ} (hK : cap (u * v) ≤ 2 ^ k) (t : ι → Classes u v) :
    exactArrayMass hK t = 1 / (Fintype.card (ι → Classes u v) : ℝ) := by
  have h (i : ι) := (KalaiProposalNormalization.eventual_pair_mass positive hK
    (classEquiv.symm (t i))).tsum_eq
  have hc := Fintype.card_congr (classEquiv (u := u) (v := v))
  simp only [exactArrayMass, h, prod_const, card_univ, div_pow, one_pow,
    Fintype.card_fun, ← hc, Nat.cast_pow]

def eventMass {k : ℕ} (hK : cap (u * v) ≤ 2 ^ k) (event : (ι → Classes u v) → Prop) : ℝ :=
  ∑ t : ι → Classes u v, if event t then exactArrayMass hK t else 0

private theorem event_mass {k : ℕ} (hK : cap (u * v) ≤ 2 ^ k) (event : (ι → Classes u v) → Prop) :
    eventMass hK event = (count event : ℝ) / (Fintype.card (ι → Classes u v) : ℝ) := by
  simp only [eventMass, exact_array_mass hK]
  rw [← sum_filter]
  simp only [count, sum_const, nsmul_eq_mul, mul_one_div]

/-- For the exact completed class sampler and a public selector depending
only on the canonical endpoint vector, at least half of the eligible
mass yields a certified proper divisor. This includes observable private
gcd exits and uses the checked public ledger and row IDs. -/
theorem guarded_ambient_success {k : ℕ} (hK : cap (u * v) ≤ 2 ^ k)
    (cop : u.Coprime (3 * v)) (start : Classes u v)
    (select : Selector (u := u) (v := v) (ι := ι) (FieldIndex := FieldIndex) (Row := Row)
      (B := B) (K := K) (Atom := Atom) (Probe := Probe))
    (keep : (ι → Classes u v) → Prop) :
    let eligible := fun t => (select (endpointClasses start t)).isSome ∧ keep (endpointClasses start t)
    let winners := fun t => eligible t ∧ (actual start select t).isSome
    (∀ t d, actual start select t = some d → proper (u * v) d.val) ∧
      eventMass hK eligible / 2 ≤ eventMass hK winners := by
  have h := guarded_count cop start select keep
  refine ⟨fun _ d _ => d.property, ?_⟩
  dsimp only at h ⊢
  rw [event_mass hK, event_mass hK, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact_mod_cast h.trans_eq (Nat.mul_comm _ _)

end Probability
end KalaiCompositeAmbient

#print axioms KalaiCompositeAmbient.fibreEquiv
#print axioms KalaiCompositeAmbient.guarded_count
#print axioms KalaiCompositeAmbient.exact_array_mass
#print axioms KalaiCompositeAmbient.guarded_ambient_success
