module

public import NativeSparseCertificate

@[expose] public section

/-! Astra 6.2. The whole printed sparse row is emitted from that row's
actual words, local probes and signed numerical ledger. -/
noncomputable section
namespace NativeSparseRows

open NativeMixedLedger NativeFixedLedger NativePrintedExtras NativeSparseIdealEntries
open Finset PublicDependencyLedger
open scoped Classical BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000

variable {N raw k : ℕ} [NeZero N] (A : Archive raw k) (F : Family N k)

private def lane : MatrixKey F → ℕ
  | .certificate (.rational _) => 0
  | .certificate (.ideal _ _) => 1
  | .certificate (.probe _ _) => 2
  | .normPrime _ => 3
  | .occurrence _ => 4
  | .normSign => 5
  | .privateParity => 6

private theorem wrong_lane (entries : List (MatrixKey F×ZMod 2)) (key : MatrixKey F)
    (n : ℕ) (one : ∀ z ∈ entries, lane F z.1 = n) (neq : lane F key ≠ n) :
    atKey entries key = 0 :=
  key_off _ _ (fun z hz e => neq (e ▸ one z hz))

private theorem rational_off (r : A.Row) (key : MatrixKey F) (h : lane F key ≠ 0) :
    atKey (NativeSparseCertificate.rational A F r) key = 0 := by
  apply wrong_lane F _ _ 0 _ h
  intro e he
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem ideal_off (r : A.Row) (key : MatrixKey F) (h : lane F key ≠ 1) :
    atKey (NativeSparseCertificate.ideal A F r) key = 0 := by
  apply wrong_lane F _ _ 1 _ h
  intro e he
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem probe_off (r : A.Row) (key : MatrixKey F) (h : lane F key ≠ 2) :
    atKey (NativeSparseCertificate.probe A F r) key = 0 := by
  apply wrong_lane F _ _ 2 _ h
  intro e he
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp he
  rfl

private theorem norm_off (r : A.Row) (key : MatrixKey F) (h : lane F key ≠ 3) :
    atKey (emittedNorm F (A.record r)) key = 0 := by
  apply wrong_lane F _ _ 3 _ h
  intro e he
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem tail_off (r : A.Row) (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup) (key : MatrixKey F) (h : lane F key < 4) :
    atKey (emittedTail A F r pu au) key = 0 := by
  apply key_off
  intro z hz eq
  have lower : 4 ≤ lane F z.1 := by
    rcases List.mem_cons.mp hz with e|rest
    · subst z; simp [lane]
    rcases List.mem_cons.mp rest with e|rest
    · subst z; simp [lane]
    · have e := List.mem_singleton.mp rest
      subst z
      simp [lane]
  rw [eq] at lower
  omega

theorem on_keys (value : Fin raw→ZMod N) (r : A.Row)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup)
    (valid : ∀ j w, w∈A.fieldRecord j r → ∀ a∈w.2, MainReturnedNormFactors.ValidNorm (F.proposal j).form a)
    (key : MatrixKey F)
    (has : key ∈ PrintedPublicMatrixLayout.keys (NativeFixedLedger.Archive.fixed A F value pu au)
      (extra A F pu au)) :
    atKey (NativeSparseCertificate.row A F r pu au) key =
      PrintedPublicMatrixLayout.bit (NativeFixedLedger.Archive.fixed A F value pu au) (extra A F pu au)
      (NativeFixedLedger.Archive.rowEmbed A pu au r) key := by
  unfold NativeSparseCertificate.row
  simp only [append_key]
  cases key with
  | normPrime p =>
    rw [rational_off A F _ _ (by simp [lane]), ideal_off A F _ _ (by simp [lane]), probe_off A F _ _ (by simp [lane]),
      tail_off A F _ _ _ _ (by simp [lane]), zero_add,zero_add,zero_add,add_zero,extra_norm A F]
  | occurrence j =>
    rw [rational_off A F _ _ (by simp [lane]), ideal_off A F _ _ (by simp [lane]), probe_off A F _ _ (by simp [lane]),
      norm_off A F _ _ (by simp [lane]),zero_add,zero_add,zero_add,zero_add,extra_occurrence A F]
  | normSign =>
    rw [rational_off A F _ _ (by simp [lane]), ideal_off A F _ _ (by simp [lane]), probe_off A F _ _ (by simp [lane]),
      norm_off A F _ _ (by simp [lane]),zero_add,zero_add,zero_add,zero_add,extra_sign A F]
  | privateParity =>
    rw [rational_off A F _ _ (by simp [lane]), ideal_off A F _ _ (by simp [lane]), probe_off A F _ _ (by simp [lane]),
      norm_off A F _ _ (by simp [lane]),zero_add,zero_add,zero_add,zero_add,extra_private A F]
  | certificate x =>
    cases x with
    | rational b =>
      rw [ideal_off A F _ _ (by simp [lane]), probe_off A F _ _ (by simp [lane]), norm_off A F _ _ (by simp [lane]),
        tail_off A F _ _ _ _ (by simp [lane]),add_zero,add_zero,add_zero,add_zero,NativeSparseCertificate.rational_at]
      symm
      change ((NativeFixedLedger.Archive.fixed A F value pu au).er
        (NativeFixedLedger.Archive.rowEmbed A pu au r) b : ZMod 2) = _
      rw [show (NativeFixedLedger.Archive.fixed A F value pu au).er
        (NativeFixedLedger.Archive.rowEmbed A pu au r) b = A.sparse r b from NativeFixedLedger.er_on _ _ _ _ _]
    | ideal j z =>
      rw [rational_off A F _ _ (by simp [lane]), probe_off A F _ _ (by simp [lane]), norm_off A F _ _ (by simp [lane]),
        tail_off A F _ _ _ _ (by simp [lane]),zero_add,add_zero,add_zero,add_zero]
      by_cases origin : A.origin r = j
      · subst j
        rw [NativeSparseCertificate.ideal_at]
        have labelled : z ∈ SelectedFieldColumns.labels (A.fieldProblem F (A.origin r)) := by
          have inCert : Key.ideal (A.origin r) z ∈
              (NativeFixedLedger.Archive.fixed A F value pu au).keys := by
            simpa [PrintedPublicMatrixLayout.keys] using has
          have fromOriginal : Key.ideal (A.origin r) z ∈ (A.ledger F value).keys := by
            rw [← NativeFixedLedger.keys_eq (A.ledger F value)
              (NativeFixedLedger.Archive.rowEmbed A pu au)
              (NativeFixedLedger.Archive.atomEmbed A (NativeFixedLedger.Archive.rowEmbed A pu au))]
            exact inCert
          simpa [Ledger.keys,NativeMixedLedger.Archive.ledger] using fromOriginal
        have good := NativeIdealSupport.eligible_label A F _ z labelled
        exact (NativeIdealSupport.fixed_ideal A F value r _ pu au _ _ good (valid _)).symm
      · have notHere : atKey (NativeSparseCertificate.ideal A F r) (.certificate (.ideal j z)) = 0 := by
          apply key_off
          intro entry hit eq
          obtain ⟨item,_,rfl⟩ := List.mem_map.mp hit
          exact origin (Key.ideal.inj (PrintedPublicMatrixLayout.Key.certificate.inj eq)).1
        rw [notHere]
        change 0 = (NativeFixedLedger.Archive.fixed A F value pu au).bit
          (NativeFixedLedger.Archive.rowEmbed A pu au r) (.ideal j z)
        have base := NativeFixedLedger.bit_on (A.ledger F value)
          (NativeFixedLedger.Archive.rowEmbed A pu au)
          (NativeFixedLedger.Archive.atomEmbed A (NativeFixedLedger.Archive.rowEmbed A pu au)) r (.ideal j z)
        change (NativeFixedLedger.Archive.fixed A F value pu au).bit
          (NativeFixedLedger.Archive.rowEmbed A pu au r) (.ideal j z) = (A.ledger F value).bit r (.ideal j z) at base
        rcases z with ⟨q,s⟩
        rw [base, NativeRowColumns.ideal_list]
        simp [NativeMixedLedger.Archive.fieldRecord,origin,PrivatePhysicalColumns.rowColumn]
    | probe j q =>
      rw [rational_off A F _ _ (by simp [lane]), ideal_off A F _ _ (by simp [lane]), norm_off A F _ _ (by simp [lane]),
        tail_off A F _ _ _ _ (by simp [lane]),zero_add,zero_add,add_zero,add_zero]
      by_cases origin : A.origin r = j
      · subst j
        rw [NativeSparseCertificate.probe_at]
        change _ = (NativeFixedLedger.Archive.fixed A F value pu au).bit
          (NativeFixedLedger.Archive.rowEmbed A pu au r) (.probe (A.origin r) q)
        rw [NativeRowColumns.fixed_probe_list]
        simp [NativeMixedLedger.Archive.fieldRecord,NativeSparseCertificate.probeValue]
      · have notHere : atKey (NativeSparseCertificate.probe A F r) (.certificate (.probe j q)) = 0 := by
          apply key_off
          intro entry hit eq
          obtain ⟨q₁,rfl⟩ := List.mem_ofFn.mp hit
          exact origin (Key.probe.inj (PrintedPublicMatrixLayout.Key.certificate.inj eq)).1
        rw [notHere]
        change 0 = (NativeFixedLedger.Archive.fixed A F value pu au).bit
          (NativeFixedLedger.Archive.rowEmbed A pu au r) (.probe j q)
        rw [NativeRowColumns.fixed_probe_list]
        simp [NativeMixedLedger.Archive.fieldRecord,origin,PrivatePhysicalColumns.rowColumn]

theorem listed (value : Fin raw→ZMod N) (r : A.Row)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup)
    (valid : ∀ j w, w∈A.fieldRecord j r → ∀ a∈w.2, MainReturnedNormFactors.ValidNorm (F.proposal j).form a)
    (entry : MatrixKey F×ZMod 2) (inRow : entry ∈ NativeSparseCertificate.row A F r pu au) :
    entry.1 ∈ PrintedPublicMatrixLayout.keys (NativeFixedLedger.Archive.fixed A F value pu au)
      (extra A F pu au) := by
  let D := NativeFixedLedger.Archive.fixed A F value pu au
  have certificate (c : Key (FieldSlot k) FifthSignedSourceWord.RationalKey F.Probe) (mem : c∈D.keys) :
      PrintedPublicMatrixLayout.Key.certificate c ∈ PrintedPublicMatrixLayout.keys D (extra A F pu au) :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ mem)))
  simp only [NativeSparseCertificate.row,List.append_assoc,List.mem_append] at inRow
  rcases inRow with item | item | item | item | item
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp item
    have support : b ∈ (A.sparse r).support := by
      simpa only [Finset.toList_toFinset] using
        (List.mem_toFinset.mpr hb : b ∈ (A.sparse r).support.toList.toFinset)
    have inBase : b ∈ D.base := A.rational_covers r support
    exact certificate _ (D.rationalKey inBase)
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp item
    have inLabels := NativeIdealSupport.label_support A F r (A.origin r) z (valid _) hz
    have inFixed : z.1 ∈ SelectedFieldColumns.labels (D.field (A.origin r)) := by
      change z.1 ∈ SelectedFieldColumns.labels (NativeFixedProblem.reindex
        (A.fieldProblem F (A.origin r)) (NativeFixedLedger.Archive.atomEmbed A
          (NativeFixedLedger.Archive.rowEmbed A pu au) (A.origin r)))
      rw [NativeFixedProblem.sameLabels]
      exact inLabels
    exact certificate _ (D.idealKey (mem_univ _) inFixed)
  · obtain ⟨q,rfl⟩ := List.mem_ofFn.mp item
    exact certificate _ (D.probeKey (mem_univ _) q)
  · obtain ⟨⟨p,e⟩,h,rfl⟩ := List.mem_map.mp item
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (norm_key A r h)))
  · rcases List.mem_cons.mp item with h|rest
    · subst entry
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
    rcases List.mem_cons.mp rest with h|rest
    · subst entry
      exact mem_union_right _ (by simp)
    · obtain rfl := List.mem_singleton.mp rest
      exact mem_union_right _ (by simp)

end NativeSparseRows
