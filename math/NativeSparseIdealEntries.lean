module

public import NativeRowColumns

@[expose] public section

/-! Astra 6.2. Emit row-local sparse ideal entries directly from the
consumed numerical factor lists, preserving duplicates and multiplicity. -/
noncomputable section
namespace NativeSparseIdealEntries

open NativeMixedLedger NativeInitializedField
open MainInternalRequestLoop (Atom Word)
open FifthSourceIncidence (pointSlope)
open SelectedFieldColumns (Label)
open MainInternalRecognizedSearch (ledgerExponent)
open PrivatePhysicalColumns (rowColumn)
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def atKey {Key : Type*} (entries : List (Key×ZMod 2)) (key : Key) : ZMod 2 :=
  (entries.map (fun z => if z.1=key then z.2 else 0)).sum

theorem cons_key {Key : Type*} (z : Key×ZMod 2) (zs : List (Key×ZMod 2)) (key : Key) :
    atKey (z::zs) key = (if z.1=key then z.2 else 0) + atKey zs key := by
  simp only [atKey,List.map_cons,List.sum_cons]

theorem append_key {Key : Type*} (xs ys : List (Key×ZMod 2)) (key : Key) :
    atKey (xs++ys) key = atKey xs key + atKey ys key := by
  simp only [atKey,List.map_append,List.sum_append]

theorem key_off {Key : Type*} (xs : List (Key×ZMod 2)) (key : Key)
    (notFound : ∀ z ∈ xs, z.1 ≠ key) : atKey xs key = 0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [cons_key, if_neg (notFound _ (List.mem_cons_self)), zero_add]
    exact ih (fun u hu => notFound u (List.mem_cons_of_mem _ hu))

theorem map_key {α β : Type*} (e : α ↪ β) (xs : List (α×ZMod 2)) (key : α) :
    atKey (xs.map (fun z => (e z.1,z.2))) (e key) = atKey xs key := by
  unfold atKey
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  change (if e z.1=e key then z.2 else 0) = if z.1=key then z.2 else 0
  rw [e.injective.eq_iff]

theorem join_key {Key : Type*} (lists : List (List (Key×ZMod 2))) (key : Key) :
    atKey lists.flatten key = (lists.map (fun xs => atKey xs key)).sum := by
  induction lists with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, atKey, List.map_append, List.sum_append] at *
    rw [ih]

theorem scale_key {Key : Type*} (entries : List (Key×ZMod 2)) (key : Key) (m : ZMod 2) :
    atKey (entries.map (fun z => (z.1,m*z.2))) key = m * atKey entries key := by
  induction entries with
  | nil => simp [atKey]
  | cons z xs ih =>
    simp only [atKey,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : z.1=key
    · rw [if_pos h,if_pos h,ih,mul_add]
    · rw [if_neg h,if_neg h,ih,zero_add,zero_add]

private theorem atomLabel_eq (p : ℕ) (x s : ZMod p) :
    ((⟨p,x⟩ : Label) = ⟨p,s⟩) ↔ x=s := by
  constructor
  · intro h
    exact (Sigma.mk.inj_iff.mp h).2.eq
  · intro h
    rw [h]

def atomEntries (allowed : ℕ→Prop) (a : Atom) : SmallPart.Factors → List (Label×ZMod 2)
  | [] => []
  | (p,e)::cs =>
    let tail := atomEntries allowed a cs
    if allowed p then (⟨p,pointSlope p a.point⟩,(e:ZMod 2))::tail else tail

theorem atom_from_factor (allowed : ℕ→Prop) (a : Atom) (fs : SmallPart.Factors) (z : Label×ZMod 2)
    (hz : z ∈ atomEntries allowed a fs) :
    ∃ pe ∈ fs, allowed pe.1 ∧ z = (⟨pe.1,pointSlope pe.1 a.point⟩,(pe.2:ZMod 2)) := by
  induction fs with
  | nil => simp [atomEntries] at hz
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    by_cases allow : allowed p
    · simp only [atomEntries, if_pos allow] at hz
      rcases List.mem_cons.mp hz with first|rest
      · exact ⟨(p,e),List.mem_cons_self,allow,first⟩
      · obtain ⟨s,mem,yes,eq⟩ := ih rest
        exact ⟨s,List.mem_cons_of_mem _ mem,yes,eq⟩
    · simp only [atomEntries, if_neg allow] at hz
      obtain ⟨s,mem,yes,eq⟩ := ih hz
      exact ⟨s,List.mem_cons_of_mem _ mem,yes,eq⟩

theorem atom_key (allowed : ℕ→Prop) (a : Atom) (q : ℕ) (s : ZMod q) (fs : SmallPart.Factors) :
    atKey (atomEntries allowed a fs) ⟨q,s⟩ =
      if allowed q then (if pointSlope q a.point=s then (ledgerExponent q fs:ZMod 2) else 0) else 0 := by
  induction fs with
  | nil => simp [atKey, atomEntries, ledgerExponent]
  | cons e fs ih =>
    obtain ⟨p,m⟩ := e
    by_cases equal : p=q
    · subst p
      by_cases good : allowed q
      · by_cases slope : pointSlope q a.point=s
        · rw [atomEntries, if_pos good, cons_key, ih]
          simp [ledgerExponent, good, slope, atomLabel_eq]
        · rw [atomEntries, if_pos good, cons_key, ih]
          simp [good, slope, atomLabel_eq]
      · simpa [atomEntries, good] using ih
    · by_cases good : allowed p
      · have neq : (⟨p,pointSlope p a.point⟩ : Label) ≠ ⟨q,s⟩ := fun h => equal (congrArg Sigma.fst h)
        simp only [atomEntries, if_pos good, atKey, List.map_cons, List.sum_cons, if_neg neq,zero_add]
        unfold ledgerExponent
        simp only [List.map_cons,if_neg equal,List.sum_cons,zero_add]
        exact ih
      · simp only [atomEntries, if_neg good, ledgerExponent, List.map_cons,List.sum_cons,if_neg equal,zero_add]
        exact ih

def wordEntries (allowed : ℕ→Prop) (W : Word) : List (Label×ZMod 2) :=
  (W.map (fun a => atomEntries allowed a a.algebraic)).flatten

theorem word_key (allowed : ℕ→Prop) (W : Word) (q : ℕ) (s : ZMod q) (good : allowed q) :
    atKey (wordEntries allowed W) ⟨q,s⟩ = MainWordIdealParity.word W q s := by
  unfold wordEntries MainWordIdealParity.word
  rw [join_key, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change atKey (atomEntries allowed a a.algebraic) ⟨q,s⟩ = MainWordIdealParity.atom a q s
  rw [atom_key, if_pos good]
  rfl

def rowEntries (allowed : ℕ→Prop) (ws : PrivateWordProduct.Records) : List (Label×ZMod 2) :=
  (ws.map (fun w => (wordEntries allowed w.2).map (fun z => (z.1,(w.1.2:ZMod 2)*z.2)))).flatten

theorem row_from_factor (allowed : ℕ→Prop) (ws : PrivateWordProduct.Records) (z : Label×ZMod 2)
    (hz : z ∈ rowEntries allowed ws) :
    ∃ w ∈ ws, ∃ a ∈ w.2, ∃ pe ∈ a.algebraic, allowed pe.1 ∧
      z.1 = ⟨pe.1,pointSlope pe.1 a.point⟩ := by
  obtain ⟨xs,record,here⟩ := List.mem_flatten.mp hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp record
  obtain ⟨key,inside,eq⟩ := List.mem_map.mp here
  obtain ⟨ys,fromAtom,which⟩ := List.mem_flatten.mp inside
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp fromAtom
  obtain ⟨pe,hpe,allow,same⟩ := atom_from_factor allowed a a.algebraic key which
  exact ⟨w,hw,a,ha,pe,hpe,allow,(congrArg Prod.fst eq).symm.trans (congrArg Prod.fst same)⟩

theorem row_key (allowed : ℕ→Prop) (ws : PrivateWordProduct.Records) (q : ℕ) (s : ZMod q)
    (good : allowed q) :
    atKey (rowEntries allowed ws) ⟨q,s⟩ = rowColumn ws (fun W => MainWordIdealParity.word W q s) := by
  unfold rowEntries rowColumn
  rw [join_key, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  change atKey ((wordEntries allowed w.2).map (fun z => (z.1,(w.1.2:ZMod 2)*z.2))) ⟨q,s⟩ = _
  rw [scale_key, word_key _ _ _ _ good]

theorem fixed_bit {N raw k : ℕ} [NeZero N] (A : Archive raw k) (F : Family N k)
    (value : Fin raw → ZMod N) (r : A.Row) (j : FieldSlot k)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup)
    (allowed : ℕ→Prop) (q : ℕ) (s : ZMod q) (good : allowed q)
    (prime : q.Prime) (leading : ((F.proposal j).A : ZMod q) ≠ 0)
    (verified : ∀ w ∈ A.fieldRecord j r, ∀ a ∈ w.2, MainReturnedNormFactors.ValidNorm (F.proposal j).form a) :
    (NativeFixedLedger.Archive.fixed A F value pu au).bit (NativeFixedLedger.Archive.rowEmbed A pu au r)
      (.ideal j ⟨q,s⟩) = atKey (rowEntries allowed (A.fieldRecord j r)) ⟨q,s⟩ :=
  (NativeRowColumns.fixed_ideal_report A F value r j pu au q s prime leading verified).trans
    (row_key allowed _ q s good).symm

end NativeSparseIdealEntries
