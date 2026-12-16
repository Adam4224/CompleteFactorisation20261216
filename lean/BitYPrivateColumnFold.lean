module

public import BitYPrivateCaps
public import BitYMetadataNumbers
public import BitYPreScan
public import BitYPreResidue
public import BitYPreCutoff

@[expose] public section

/-! Visit each auxiliary field once using a binary countdown. Each
metadata receipt is consumed immediately and the loop keeps a sum. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open BitYMetadata (output)
open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def columnSlot {s : ℕ} : FieldSlot s → T
  | none => .nil
  | some i => .pair (num i.val) .nil

def columnValue (fixed : ℕ) (p : ProbeNumbers) := fixed+p.count+p.bad.natAbs.size

structure ColumnMeta (p : ProbeNumbers) (v : T) : Prop where
  bad : v.left=integer p.bad
  count : v.right.right.right.right.left=num p.count

def ColumnReads {s : ℕ} (a : FieldSlot s → ProbeNumbers) (table : T) (fee : ℕ) : Prop :=
  ∀ i, ∃ v, Call table (columnSlot i) v fee ∧ ColumnMeta (a i) v

def columnPart : T :=
  let x := T.fst .arg
  let p := T.snd .arg
  let count := T.fst (.snd (.snd (.snd (.snd p))))
  let bits := T.app sizeCode (.app absCode (.fst p))
  .app (.app addCode (.app (.app addCode x) count)) bits

def columnPartPrice (fixed : ℕ) (p : ProbeNumbers) : ℕ :=
  15*fixed.size+64*p.count.size+53*p.bad.natAbs.size+
    15*(fixed+p.count).size+64*p.bad.natAbs.size.size+90

theorem column_part (fixed : ℕ) (p : ProbeNumbers) {v : T} (h : ColumnMeta p v) (ρ : T) :
    Within columnPart (.pair (.pair (num fixed) v) ρ) (num (columnValue fixed p)) (columnPartPrice fixed p) := by
  have input : Within .arg (.pair (.pair (num fixed) v) ρ) (.pair (num fixed) v) 2 := .arg
  have bad := input.right.fst
  rw [h.bad] at bad
  obtain ⟨_,paid,ev⟩ := bad
  obtain ⟨u,charge,run⟩ := BitYArithmetic.abs_counted ev
  have abs : Within (.app absCode (.fst (.snd .arg))) (.pair (.pair (num fixed) v) ρ)
      (num p.bad.natAbs) (4+15*p.bad.natAbs.size+15) := ⟨u,by omega,run⟩
  have count := input.right.snd.snd.snd.snd.fst
  rw [h.count] at count
  have parts := add_apply input.left count
  exact (add_apply parts (size_apply abs)).mono (by unfold columnPartPrice; omega)

def columnAfterIndex : T :=
  let loop := T.snd .outer
  let table := T.fst (.snd loop)
  let fixed := T.snd (.snd loop)
  let next := T.app table (.mk .arg (.literal .nil))
  let entry := T.app (.lam columnPart) (.mk fixed next)
  .app (.app addCode (.app loop .arg)) entry

def columnFold : T :=
  .branch .arg (.literal (num 0)) (.app (.lam columnAfterIndex) (.app predCode .arg))

def tableAt {s : ℕ} (a : FieldSlot s → ProbeNumbers) (j : ℕ) : ProbeNumbers :=
  if edge : j<s then a (some ⟨j,edge⟩) else a none

def columnPrefix {s : ℕ} (fixed : ℕ) (a : FieldSlot s → ProbeNumbers) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, columnValue fixed (tableAt a i)

theorem column_fold_counted {s : ℕ} (fixed : ℕ) (a : FieldSlot s → ProbeNumbers) (table : T)
    (W fee entryFee : ℕ) (calls : ColumnReads a table fee)
    (entry : ∀ i, columnPartPrice fixed (a i)≤entryFee ∧ (columnValue fixed (a i)).size≤W)
    (sum : ∀ j≤s, (columnPrefix fixed a j).size≤W) (j : ℕ) (fit : j≤s) :
    Call (.pair columnFold (.pair table (num fixed))) (num j) (num (columnPrefix fixed a j))
      ((j+1)*(fee+entryFee+79*W+15*s.size+130)) := by
  induction j with
  | zero =>
    apply Call.body
    simp only [columnPrefix,Finset.range_zero,Finset.sum_empty]
    have nilRep : Within .arg (.pair (num 0) (.pair columnFold (.pair table (num fixed)))) .nil 2 := num_zero ▸ Within.arg
    exact (Within.no nilRep Within.literal).mono (by omega)
  | succ j ih =>
    let env := T.pair (num (j+1)) (.pair columnFold (.pair table (num fixed)))
    let work := T.pair (num j) (.pair columnAfterIndex env)
    let i : Fin s := ⟨j,by omega⟩
    have arg : Within .arg env (num (j+1)) 2 := .arg
    have prev := pred_visit arg
    rw [Nat.add_sub_cancel] at prev
    have idx : Within .arg work (num j) 2 := .arg
    have closure : Within (.snd .outer) work (.pair columnFold (.pair table (num fixed))) 4 := Within.outer.right
    have t : Within (.fst (.snd (.snd .outer))) work table 6 := closure.right.left
    have f : Within (.snd (.snd (.snd .outer))) work (num fixed) 6 := closure.right.right
    obtain ⟨_,hit,shape⟩ := calls (some i)
    have read := hit.run t (Within.mk idx Within.literal)
    have present := Within.app Within.lam (Within.mk f read) (column_part fixed (a (some i)) shape (.pair columnPart work))
    have ran := (ih (Nat.le_of_succ_le fit)).run closure idx
    have fees := entry (some i)
    have width := sum j (Nat.le_of_succ_le fit)
    have jWidth := Nat.size_le_size fit
    have next := add_apply ran present
    have resultEq : columnPrefix fixed a (j+1)=columnPrefix fixed a j+columnValue fixed (a (some i)) := by
      unfold columnPrefix
      rw [Finset.sum_range_succ]
      simp only [tableAt,dite_eq_left (Nat.lt_of_succ_le fit),i]
    rw [resultEq]
    apply Call.body
    refine (Within.positive arg (Nat.succ_pos j) (Within.app Within.lam prev next)).mono ?_
    simp only [Nat.add_mul,Nat.one_mul]
    omega

theorem column_prefix_full {s : ℕ} (fixed : ℕ) (a : FieldSlot s → ProbeNumbers) :
    columnPrefix fixed a s = (List.ofFn (fun i : Fin s => columnValue fixed (a (some i)))).sum := by
  rw [columnPrefix,List.sum_ofFn,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tableAt,dite_eq_left i.isLt]

end BitYPrivate
