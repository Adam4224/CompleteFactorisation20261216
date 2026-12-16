module

public import KalaiCompositeHalving
public import KalaiProposalNormalization
public import PublicDependencyOutput

@[expose] public section

/-! Astra 6.2. General-order canonical class draws and the checked
private comparison for a fixed public endpoint fibre. -/

noncomputable section
namespace KalaiCompositeRow
open Finset KalaiClassLaw KalaiAcceptedIdeal KalaiCompositeHalving
open RamifiedTranslation PrivateLocalization PrivateIdealNorm
open PublicDependencyLedger PublicDependencyLedger.Ledger SelectedFieldColumns
open scoped Classical BigOperators nonZeroDivisors

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

private theorem leftPos : 0 < u := (by decide : 0 < 2).trans (Fact.out : 2 < u)
private theorem rightPos : 0 < v := (by decide : 0 < 2).trans (Fact.out : 2 < v)
theorem positive : 0 < u * v := Nat.mul_pos leftPos rightPos

theorem large : 4 < u * v := by
  have hu : 3 ≤ u := Nat.succ_le_iff.mpr (Fact.out : 2 < u)
  have hv : 3 ≤ v := Nat.succ_le_iff.mpr (Fact.out : 2 < v)
  exact (by decide : 4 < 3 * 3).trans_le (Nat.mul_le_mul hu hv)

theorem negative : -3 * (u : ℤ) * (v : ℤ) < 0 := by
  have hu : 0 < (u : ℤ) := Int.natCast_pos.mpr leftPos
  have hv : 0 < (v : ℤ) := Int.natCast_pos.mpr rightPos
  nlinarith only [mul_pos hu hv]

instance orderDomain : IsDomain (R u v) := QuadraticSwitch.negativeDomain negative
instance residueNonzero : NeZero (u * v) := ⟨positive.ne'⟩
instance residueNontrivial : Nontrivial (A u v) :=
  ZMod.nontrivial_iff.mpr ((by decide : 1 < 4).trans (large (u := u) (v := v))).ne'

abbrev Classes (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] := ClassGroup (R u v)

def reducedEquiv : Reduced (u * v) ≃ Accepted (-3 * (u : ℤ) * (v : ℤ)) :=
  Equiv.cast (congrArg Accepted (by dsimp [disc]; push_cast; ring))

def classEquiv : Reduced (u * v) ≃ Classes u v :=
  reducedEquiv.trans (KalaiClassSurjectivity.reduced_classes negative)

instance classFintype : Fintype (Classes u v) := Fintype.ofEquiv _ classEquiv

def canonical (c : Classes u v) : NormRep u v :=
  let x := reducedEquiv (classEquiv.symm c)
  ⟨x.unitIdeal, x.ideal, x.integral_eq, x.a, x.norm_witness⟩

theorem canonical_represents (c : Classes u v) : (canonical c).classOf = c :=
  classEquiv.apply_symm_apply c

private theorem cast_a {d d' : ℤ} (he : d = d') (x : Accepted d) :
    (Equiv.cast (congrArg Accepted he) x).a = x.a := by cases he; rfl

theorem canonical_norm (c : Classes u v) : (canonical c).norm = (classEquiv.symm c).a :=
  cast_a (by dsimp [disc]; push_cast; ring) _

theorem norm_divisor (c : Classes u v) (hn : ¬ IsUnit ((canonical c).norm : A u v)) :
    proper (u * v) ((canonical c).norm.gcd (u * v)) := by
  rw [canonical_norm] at hn ⊢
  rcases KalaiClassSurjectivity.norm_unit_or_proper_divisor large (classEquiv.symm c) with h | h
  · exact (hn ((ZMod.isUnit_iff_coprime _ _).mpr h)).elim
  · exact h

theorem reduction_nonempty (I J : NormRep u v) (t : Half I J)
    (iu : IsUnit (I.norm : A u v)) (ju : IsUnit (J.norm : A u v))
    (tu : IsUnit ((canonical t.val).norm : A u v)) :
    Nonempty (RowReduction I J t.val) := by
  let T := canonical t.val
  let L := I.unitIdeal * T.unitIdeal ^ 2
  let Lint := I.integral * T.integral ^ 2
  have hL : (L : FractionalIdeal (R u v)⁰ (FractionRing (R u v))) = ↑Lint := by
    simp only [L, Lint, pow_two, Units.val_mul, I.integralEq, T.integralEq,
      FractionalIdeal.coeIdeal_mul]
  have hw : witness Lint ((I.norm * T.norm ^ 2 : ℕ) : ℤ) := by
    push_cast
    simpa only [Lint, pow_two] using multiply I.normCert (multiply T.normCert T.normCert)
  have hc : ClassGroup.mk (FractionRing (R u v)) L = ClassGroup.mk (FractionRing (R u v)) J.unitIdeal := by
    simp only [L, map_mul, map_pow]
    change I.classOf * (canonical t.val).classOf ^ 2 = J.classOf
    rw [canonical_represents]
    exact t.property
  have hLunit : IsUnit ((I.norm * T.norm ^ 2 : ℕ) : A u v) := by
    push_cast
    exact iu.mul (tu.pow 2)
  obtain ⟨z, hz, _⟩ := PrivateRepresentative.localOfClass hL J.integralEq hw J.normCert hLunit ju hc
  exact ⟨⟨T, canonical_represents t.val, tu, z, hz⟩⟩

section Plan
variable {ι FieldIndex Row B : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

def selectedPrivate (rows privateRows : Finset Row) : Finset Row := rows.filter (· ∈ privateRows)

def checkSelection (D : Ledger (u * v) FieldIndex Row B K Atom Probe)
    (rows privateRows : Finset Row) (mark : Row) : Bool :=
  decide (D.check rows = true ∧ mark ∈ selectedPrivate rows privateRows ∧
    (∑ r ∈ rows, if r ∈ privateRows then (1 : ZMod 2) else 0) = 0)

private theorem check_sound (D : Ledger (u * v) FieldIndex Row B K Atom Probe)
    (rows privateRows : Finset Row) (mark : Row) (h : checkSelection D rows privateRows mark = true) :
    D.check rows = true ∧ mark ∈ selectedPrivate rows privateRows ∧
      Even (selectedPrivate rows privateRows).card := by
  obtain ⟨hc, hm, he⟩ := of_decide_eq_true h
  have hsum : (∑ r ∈ rows, if r ∈ privateRows then (1 : ZMod 2) else 0) =
      ((selectedPrivate rows privateRows).card : ZMod 2) := by
    rw [← sum_filter]
    simp [selectedPrivate]
  rw [hsum] at he
  exact ⟨hc, hm, even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp he)⟩

structure CheckedPlan (ends : ι → Classes u v) where
  ledger : Ledger (u * v) FieldIndex Row B K Atom Probe
  rows : Finset Row
  privateRows : Finset Row
  mark : Row
  checked : checkSelection ledger rows privateRows mark = true
  setup : ∀ j ∈ ledger.fields, Prepared (ledger.field j)
  usable : ∀ j ∈ ledger.fields, SignedCertificates.Usable (ledger.field j).beta (ledger.field j).f
    (ledger.field j).A (ledger.field j).keep (ledger.field j).probes
  source : {r : Row // r ∈ selectedPrivate rows privateRows} ↪ ι
  visited : Finset ι
  sourceVisited : ∀ r, source r ∈ visited
  endpointRows : ∀ i : selectedPrivate rows privateRows,
    (ledger.value i : A u v) = (canonical (ends (source i))).norm
  auxiliaryRows : ∀ i ∈ rows, i ∉ privateRows → (ledger.value i : A u v) = 1

variable {ends : ι → Classes u v}
variable (P : CheckedPlan (FieldIndex := FieldIndex) (Row := Row) (B := B) (K := K)
  (Atom := Atom) (Probe := Probe) ends)

def CheckedPlan.publicRoot : A u v := P.ledger.candidate P.rows

theorem CheckedPlan.public_certified :
    P.ledger.output P.rows = some P.publicRoot ∧
      P.publicRoot ^ 2 =
        ∏ i : selectedPrivate P.rows P.privateRows, ((canonical (ends (P.source i))).norm : A u v) := by
  have hc := check_sound P.ledger P.rows P.privateRows P.mark P.checked
  obtain ⟨ho, hs, _⟩ := P.ledger.certified P.rows hc.1 P.setup P.usable
  refine ⟨ho, hs.trans ?_⟩
  calc
    P.ledger.target P.rows = ∏ i ∈ P.rows, (P.ledger.value i : A u v) := Units.coe_prod _ _
    _ = ∏ i ∈ selectedPrivate P.rows P.privateRows, (P.ledger.value i : A u v) := by
      symm
      apply prod_subset (filter_subset _ _)
      intro i hi outside
      exact P.auxiliaryRows i hi (fun inside => outside (mem_filter.mpr ⟨hi, inside⟩))
    _ = ∏ i : selectedPrivate P.rows P.privateRows, (P.ledger.value i : A u v) :=
      (prod_coe_sort _ _).symm
    _ = _ := prod_congr rfl (fun i _ => P.endpointRows i)

def blocked (start : Classes u v) (ends : ι → Classes u v) (visited : Finset ι)
    (t : RawFibre (canonical start) (canonical ∘ ends)) : Prop :=
  ¬ IsUnit ((canonical start).norm : A u v) ∨
    ∃ i ∈ visited, ¬ IsUnit ((canonical (t i).val).norm : A u v) ∨
      ¬ IsUnit ((canonical (ends i)).norm : A u v)

theorem blocked_divisor (start : Classes u v) (ends : ι → Classes u v) (visited : Finset ι)
    (t : RawFibre (canonical start) (canonical ∘ ends)) (h : blocked start ends visited t) :
    ∃ d : ℕ, proper (u * v) d := by
  rcases h with h | ⟨i, _, h | h⟩
  · exact ⟨_, norm_divisor start h⟩
  · exact ⟨_, norm_divisor (t i).val h⟩
  · exact ⟨_, norm_divisor (ends i) h⟩

theorem selected_units (start : Classes u v)
    (t : RawFibre (canonical start) (canonical ∘ ends)) (h : ¬ blocked start ends P.visited t) :
    IsUnit ((canonical start).norm : A u v) ∧
      ∀ i : selectedPrivate P.rows P.privateRows,
        IsUnit ((canonical (ends (P.source i))).norm : A u v) ∧
        IsUnit ((canonical (t (P.source i)).val).norm : A u v) := by
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩ <;> by_contra he
  · exact h (Or.inl he)
  · exact h (Or.inr ⟨_, P.sourceVisited i, Or.inr he⟩)
  · exact h (Or.inr ⟨_, P.sourceVisited i, Or.inl he⟩)

def checkedData (start : Classes u v) (t : RawFibre (canonical start) (canonical ∘ ends))
    (h : ¬ blocked start ends P.visited t) (i : selectedPrivate P.rows P.privateRows) :
    RowReduction (canonical start) (canonical (ends (P.source i))) (t (P.source i)).val :=
  let hu := selected_units P start t h
  Classical.choice (reduction_nonempty _ _ (t (P.source i)) hu.1 (hu.2 i).1 (hu.2 i).2)

def fibreResult (start : Classes u v) (t : RawFibre (canonical start) (canonical ∘ ends)) :
    Option {d : ℕ // proper (u * v) d} :=
  if h : blocked start ends P.visited t then
    some ⟨(blocked_divisor start ends P.visited t h).choose,
      (blocked_divisor start ends P.visited t h).choose_spec⟩
  else
    let y := compareValue P.source (blocked start ends P.visited) (checkedData P start) t
    let d := (y - P.publicRoot).val.gcd (u * v)
    if hd : proper (u * v) d then some ⟨d, hd⟩ else none

theorem fibre_result_some (start : Classes u v) (t : RawFibre (canonical start) (canonical ∘ ends)) :
    (fibreResult P start t).isSome ↔
      blocked start ends P.visited t ∨
      separates P.publicRoot (compareValue P.source (blocked start ends P.visited)
        (checkedData P start) t) := by
  by_cases h : blocked start ends P.visited t
  · simp [fibreResult, h]
  · simp only [fibreResult, dif_neg h, false_or, separates]
    split <;> simp_all

theorem checked_fibre_half (start : Classes u v) (cop : u.Coprime (3 * v))
    [Fintype (RawFibre (canonical start) (canonical ∘ ends))] :
    Fintype.card (RawFibre (canonical start) (canonical ∘ ends)) ≤
      2 * ((univ : Finset (RawFibre (canonical start) (canonical ∘ ends))).filter
        (fun t => (fibreResult P start t).isSome)).card := by
  let Ω := RawFibre (canonical start) (canonical ∘ ends)
  by_cases hu : ∃ t : Ω, ¬ blocked start ends P.visited t
  · obtain ⟨t, ht⟩ := hu
    have units := selected_units P start t ht
    have h := check_sound P.ledger P.rows P.privateRows P.mark P.checked
    have parity : Even (Fintype.card {r : Row // r ∈ selectedPrivate P.rows P.privateRows}) := by
      simpa only [Fintype.card_coe] using h.2.2
    have hhalf := actual_class_fibre_half (Fact.out : 2 < u) (Fact.out : 2 < v) cop
      (canonical start) (canonical ∘ ends) P.source ⟨P.mark, h.2.1⟩
      (blocked start ends P.visited) (checkedData P start) parity units.1 (fun i => (units.2 i).1)
      P.publicRoot P.public_certified.2
    convert hhalf using 1
    apply congrArg (fun s : Finset Ω => 2 * s.card)
    exact filter_congr (fun t _ => fibre_result_some P start t)
  · have h : (univ : Finset Ω).filter (fun t => (fibreResult P start t).isSome) = univ := by
      apply filter_true_of_mem
      intro t _
      exact (fibre_result_some P start t).mpr (Or.inl (not_not.mp (fun ht => hu ⟨t, ht⟩)))
    rw [h, card_univ]
    omega

end Plan
end KalaiCompositeRow

#print axioms KalaiCompositeRow.canonical_represents
#print axioms KalaiCompositeRow.reduction_nonempty
#print axioms KalaiCompositeRow.CheckedPlan.public_certified
#print axioms KalaiCompositeRow.checked_fibre_half
