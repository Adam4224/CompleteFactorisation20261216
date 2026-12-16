module

public import BitPublicRationalReserve
public import BitPublicReconstructionReserve
public import BitPublicFinalClock

@[expose] public section

/-! Astra 6.2. Reserve the deterministic public backend from the
selected archive and current chronological scalar log. -/
namespace BitPublicBackendReserve

open MainInternalChildLoop (Outcome)
open NativeMixedLedger NativeObservedArchive
open LiteralSelectedRows (absolute pickRows)
open LiteralPublicFactorJoin (Factor)
open BitPublicModularClock (unitTicks natPowerRun natPower_bound)
open BitPublicFinalClock (selectRun select_value foldRun compareRun)
open BitPublicReconstructionReserve (itineraryBudget itinerary_ceiling)

set_option maxHeartbeats 11500000
set_option maxRecDepth 27000

def entries {raw k : ℕ} (archive : Archive raw k) (ids : List archive.Row) :=
  ids.flatMap (fun r=>NativePhysicalExponents.entries (slotID (archive.origin r)) (archive.record r))

def publicBudget {N raw k : ℕ} (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) : ℕ :=
  let xs := entries archive ids
  let visits := archive.privateRows.length+archive.pivotRows.length+1
  BitPublicRationalReserve.ceiling A N xs+itineraryBudget A archive F ids (LiteralArchiveSquare.itinerary k)+
    (64*(A+1)*(ids.length+1)*visits+
      64*(A+1)*(xs.length+1)*(BitPublicBackendClock.keyWidths xs+1)^2)

theorem public_ceiling {N raw k : ℕ} [NeZero N] (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) : (BitPublicBackendClock.runRows A archive F ids).2≤publicBudget A archive F ids := by
  let xs := entries archive ids
  let rational := BitPublicBackendClock.rationalRun A F.keyResidue xs
  let visits := archive.privateRows.length+archive.pivotRows.length+1
  let setup := 64*(A+1)*(ids.length+1)*visits+
    64*(A+1)*(xs.length+1)*(BitPublicBackendClock.keyWidths xs+1)^2
  have rat := BitPublicRationalReserve.rational_ceiling A F.keyResidue xs
  change (match rational.1 with
    | .failed => (.failed,rational.2+setup)
    | .factor d hd => (.factor d hd,rational.2+setup)
    | .row a =>
      let out := BitPublicBackendClock.itineraryRun A archive F ids (LiteralArchiveSquare.itinerary k) a
      (out.1,rational.2+out.2+setup) : BitPublicOrderClock.Run (Outcome N (ZMod N))).2≤_
  cases rational.1 with
  | failed => exact Nat.add_le_add_right (rat.trans (Nat.le_add_right _ _)) _
  | factor d hd => exact Nat.add_le_add_right (rat.trans (Nat.le_add_right _ _)) _
  | row a =>
    exact Nat.add_le_add_right (Nat.add_le_add rat
      (itinerary_ceiling A archive F ids (LiteralArchiveSquare.itinerary k) a)) _

def selectPrice (A rows w : ℕ) : ℕ := (A+1)+rows*(32*(A+1)*(2*w+1))

theorem select_ceiling {X : Type} (A w : ℕ) (ids : List ℕ) (rows : List (ℕ×X))
    (hi : ∀i∈ids,i.size≤w) (hr : ∀x∈rows,x.1.size≤w) :
    (selectRun A ids rows).2≤selectPrice A rows.length w := by
  induction rows generalizing ids with
  | nil => cases ids <;> simp only [selectRun,List.length_nil,selectPrice,zero_mul,add_zero,le_refl]
  | cons p rows ih =>
    obtain ⟨j,x⟩ := p
    cases ids with
    | nil => exact Nat.le_add_right _ _
    | cons i is =>
      have head : 32*(A+1)*(i.size+j.size+1)≤32*(A+1)*(2*w+1) := by
        have iFit := hi i (List.mem_cons_self)
        have jFit := hr (j,x) (List.mem_cons_self)
        exact Nat.mul_le_mul_left _ (by dsimp only at jFit; omega)
      have right := fun p hp=> hr p (List.mem_cons_of_mem _ hp)
      have one (results : List ℕ) (ok : ∀v∈results,v.size≤w) :
          32*(A+1)*(i.size+j.size+1)+(selectRun A results rows).2≤selectPrice A ((j,x)::rows).length w := by
        refine (Nat.add_le_add head (ih results ok right)).trans_eq ?_
        simp only [selectPrice,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        ring
      by_cases h : j=i
      · simp only [selectRun,if_pos h]
        exact one is (fun v hv=>hi v (List.mem_cons_of_mem _ hv))
      · by_cases lt : j< i
        · simp only [selectRun,if_neg h,if_pos lt]
          exact one (i::is) hi
        · simp only [selectRun,if_neg h,if_neg lt]
          apply head.trans
          unfold selectPrice
          simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
          exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

def scalarPrice (A N len rows w : ℕ) : ℕ :=
  selectPrice A rows w+(3*(len/2).size+1)*unitTicks A N+(2*len+2)*unitTicks A N

theorem scalar_ceiling {N : ℕ} (A w start : ℕ) (ids : List ℕ) (rows : List (ℕ×PrivateChronological.Row N))
    (hi : ∀i∈ids,i.size≤w) (hr : ∀x∈rows,x.1.size≤w) :
    (foldRun A start ids rows).2≤scalarPrice A N ids.length rows.length w := by
  have counted := select_ceiling A w ids rows hi hr
  unfold foldRun
  dsimp only
  cases got : (selectRun A ids rows).1 with
  | none => exact counted.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | some found =>
    have returned : PrivateChronologicalScalars.select ids rows=some found := (select_value A ids rows).symm.trans got
    have len : found.length=ids.length := by
      have order := congrArg List.length (PrivateChronologicalScalars.select_exact returned).1
      simpa only [List.length_map] using order
    have powered := natPower_bound A (start:ZMod N) (ids.length/2)
    change (selectRun A ids rows).2+(natPowerRun A (start:ZMod N) (ids.length/2)).2+
      (found.length+ids.length+2)*unitTicks A N≤_
    rw [len,show ids.length+ids.length=2*ids.length by omega]
    exact Nat.add_le_add_right (Nat.add_le_add counted powered) _

def columnWidth {X : Type} (raw : ℕ) (rows : List (ℕ×X)) :=
  rows.foldl (fun s x=>max s x.1.size) raw.size

private theorem width_column {X : Type} (rows : List (ℕ×X)) (b : ℕ) :
    b≤rows.foldl (fun s x=>max s x.1.size) b := by
  induction rows generalizing b with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact (le_max_left _ _).trans (ih _)

private theorem column_fit {X : Type} (raw : ℕ) (rows : List (ℕ×X)) (x : ℕ×X) (mem : x∈rows) :
    x.1.size≤columnWidth raw rows := by
  have contains (b : ℕ) (rows : List (ℕ×X)) (h : x∈rows) :
      x.1.size≤rows.foldl (fun s a=>max s a.1.size) b := by
    induction rows generalizing b with
    | nil => exact (List.not_mem_nil h).elim
    | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl|h
      · exact (le_max_right _ _).trans (width_column _ _)
      · exact ih _ h
  exact contains raw.size rows mem

def tags {raw k : ℕ} (archive : Archive raw k) : List (ℕ×PrivateWordProduct.Records) :=
  archive.privateRows.map (fun p=>(p.1.val,p.2))

def selectWidth {N raw k : ℕ} (archive : Archive raw k) (scalars : List (ℕ×PrivateChronological.Row N)) :=
  max (columnWidth 0 (tags archive)) (columnWidth 0 scalars)

private theorem absolute_fit {N raw k : ℕ} (archive : Archive raw k) (ids : List archive.Row)
    (scalars : List (ℕ×PrivateChronological.Row N)) (i : ℕ) (mem : i∈absolute archive ids) :
    i.size≤selectWidth archive scalars := by
  unfold absolute at mem
  have found := (List.mergeSort_perm _ _).mem_iff.mp mem
  obtain ⟨r,_,slot⟩ := List.mem_filterMap.mp found
  cases r with
  | inl r =>
    have same : ((archive.privateRows.get r).1:ℕ)=i := Option.some.inj slot
    have present : ((archive.privateRows.get r).1.val,(archive.privateRows.get r).2)∈tags archive :=
      List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩
    rw [←same]
    exact (column_fit 0 (tags archive) _ present).trans (le_max_left _ _)
  | inr r => cases slot

private theorem absolute_length {raw k : ℕ} (archive : Archive raw k) (ids : List archive.Row) :
    (absolute archive ids).length≤ ids.length :=
  (List.mergeSort_perm _ _).length_eq.le.trans (List.length_filterMap_le _ _)

private theorem scalar_mono (A N l l' r w : ℕ) (f : l≤l') :
    scalarPrice A N l r w≤scalarPrice A N l' r w := by
  have half : l/2≤l'/2 := Nat.div_le_div_right f
  have exponent := Nat.size_le_size half
  unfold scalarPrice
  gcongr

def cmpPrice (A N : ℕ) : ℕ := (2*N.size+8)*unitTicks A N

theorem cmp_ceiling {N : ℕ} [NeZero N] (A : ℕ) (r z : ZMod N) :
    (compareRun A r z).2≤cmpPrice A N := by
  have len := Nat.size_le_size (ZMod.val_lt (r-z)).le
  have nodes := NativePrimeInstructionClock.gcd_count (r-z).val N
  exact Nat.mul_le_mul_right _ (by omega)

def budget {N raw k : ℕ} (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (scalars : List (ℕ×PrivateChronological.Row N)) (payload : List (ℕ×ZMod 2)) : ℕ :=
  let ids := pickRows archive payload
  let rowCount := archive.privateRows.length+archive.pivotRows.length+1
  64*(A+1)*(rowCount+payload.length+1)+publicBudget A archive F ids+
    scalarPrice A N ids.length scalars.length (selectWidth archive scalars)+
    128*(A+1)*(ids.length+1)*(rowCount+1)+3*unitTicks A N+cmpPrice A N

theorem finish_ceiling {N raw k : ℕ} [NeZero N] (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (start : ℕ) (scalars : List (ℕ×PrivateChronological.Row N)) (payload : List (ℕ×ZMod 2)) :
    (BitPublicFinalClock.finish A archive F start scalars payload).2≤budget A archive F scalars payload := by
  let ids := pickRows archive payload
  let «public» := BitPublicBackendClock.runRows A archive F ids
  let rowCount := archive.privateRows.length+archive.pivotRows.length+1
  let first := 64*(A+1)*(rowCount+payload.length+1)
  let privateIDs := absolute archive ids
  let selection := 128*(A+1)*(ids.length+1)*(rowCount+1)
  let reached := foldRun A start privateIDs scalars
  have pub := public_ceiling A archive F ids
  have all (i : ℕ) (h : i∈privateIDs) : i.size≤selectWidth archive scalars :=
    absolute_fit archive ids scalars i h
  have log (p : ℕ×PrivateChronological.Row N) (mem : p∈scalars) :
      p.1.size≤selectWidth archive scalars :=
    (column_fit 0 scalars p mem).trans (le_max_right _ _)
  have priv := (scalar_ceiling A (selectWidth archive scalars) start privateIDs scalars all
    log).trans (scalar_mono A N _ _ _ _ (absolute_length archive ids))
  have firstCap : first+«public».2≤budget A archive F scalars payload := by
    unfold budget
    change first+«public».2≤first+publicBudget A archive F ids+
      scalarPrice A N ids.length scalars.length (selectWidth archive scalars)+selection+3*unitTicks A N+cmpPrice A N
    exact (Nat.add_le_add_left pub first).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  change (match «public».1 with
    | .failed => (none,first+«public».2)
    | .factor d hd => (some ⟨d,hd⟩,first+«public».2)
    | .row z =>
      let paid := first+«public».2+reached.2+selection
      match reached.1 with
      | none => (none,paid)
      | some r => if r^2=z^2 then
        let comparison := compareRun A r z
        (comparison.1,paid+3*unitTicks A N+comparison.2)
        else (none,paid+3*unitTicks A N) :
      BitPublicOrderClock.Run (Option (Factor N))).2≤_
  cases «public».1 with
  | failed => exact firstCap
  | factor d hd => exact firstCap
  | row z =>
    change «public».2≤publicBudget A archive F ids at pub
    change reached.2≤scalarPrice A N ids.length scalars.length (selectWidth archive scalars) at priv
    change _≤first+publicBudget A archive F ids+
      scalarPrice A N ids.length scalars.length (selectWidth archive scalars)+selection+3*unitTicks A N+cmpPrice A N
    cases reported : reached.1 with
    | none => simp only [reported]; omega
    | some r =>
      by_cases sq : r^2=z^2
      · have cmp := cmp_ceiling A r z
        simp only [reported,if_pos sq]
        omega
      · simp only [reported,if_neg sq]
        omega

def reserve {N raw k : ℕ} [NeZero N] (A left : ℕ) (archive : Archive raw k) (F : Family N k)
    (start : ℕ) (scalars : List (ℕ×PrivateChronological.Row N)) (payload : List (ℕ×ZMod 2)) :
    Option (Option (Factor N)×ℕ) :=
  let cap := budget A archive F scalars payload
  if cap≤left then
    some ((BitPublicFinalClock.finish A archive F start scalars payload).1,left-cap)
  else none

theorem reserve_value {N raw k : ℕ} [NeZero N] (A left : ℕ) (archive : Archive raw k) (F : Family N k)
    (start : ℕ) (scalars : List (ℕ×PrivateChronological.Row N)) (payload : List (ℕ×ZMod 2))
    (fit : budget A archive F scalars payload≤left) :
    reserve A left archive F start scalars payload=
      some (LiteralCompletedBackend.continuePayload archive F start scalars payload,
        left-budget A archive F scalars payload) := by
  simp only [reserve,if_pos fit,BitPublicFinalClock.finish_value]

end BitPublicBackendReserve

set_option linter.hashCommand false in
#print axioms BitPublicBackendReserve.finish_ceiling
set_option linter.hashCommand false in
#print axioms BitPublicBackendReserve.reserve_value
