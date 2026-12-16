module

public import RetainedBitRationalPreparation
public import Mathlib.Data.Nat.Size
public import RetainedSparseCharge

@[expose] public section

/-! Astra 6.2. Exact occurrence charges of the physical record stream.
Multiplicities affect the parity weights and do not replicate a stored
factor entry. -/
namespace RetainedEmittedPrice
open NativeMixedLedger NativeSparseIdealEntries NativePrintedExtras
open RetainedBitRationalPreparation
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open scoped Classical

private theorem write_length {X Y : Type*} (xs : List X) (f : X→List Y) :
    ((xs.map f).flatten).length=(xs.map (fun x=>(f x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.length_append,List.sum_cons,ih]

private theorem sum_map_mono {X : Type*} (xs : List X) (f g : X→ℕ)
    (le : ∀ x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le x (List.mem_cons_self))
      (ih (fun x hx=>le x (List.mem_cons_of_mem _ hx)))

def rationalWordSlots (W : Word) : ℕ := (W.map (fun a=>a.rational.length+2)).sum
def idealWordSlots (W : Word) : ℕ := (W.map (fun a=>a.algebraic.length)).sum
def rationalSlots (ws : Records) : ℕ := (ws.map (fun w=>rationalWordSlots w.2)).sum
def idealSlots (ws : Records) : ℕ := (ws.map (fun w=>idealWordSlots w.2)).sum
def wordAtoms (ws : Records) : ℕ := (ws.map (fun w=>w.2.length)).sum

theorem rational_count (tag : ℕ) (ws : Records) :
    (NativePhysicalExponents.entries tag ws).length=rationalSlots ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [NativePhysicalExponents.entries,List.length_append,write_length,List.length_map,ih,
      rationalSlots,List.map_cons,List.sum_cons]
    unfold rationalWordSlots
    congr 2
    apply List.map_congr_left
    intro a _
    simp only [FifthSignedSourceWord.correction,List.length_cons,List.length_map]

private theorem atom_debit (a : Atom) (test : ℕ→Prop) (ps : SmallPart.Factors) :
    (atomEntries test a ps).length≤ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨x,e⟩ := p
    simp only [atomEntries]
    split <;> simp only [List.length_cons] <;> omega

theorem ideal_count (test : ℕ→Prop) (ws : Records) :
    (rowEntries test ws).length≤ idealSlots ws := by
  unfold rowEntries idealSlots
  rw [write_length]
  apply sum_map_mono
  intro w _
  rw [List.length_map,wordEntries,write_length]
  unfold idealWordSlots
  exact sum_map_mono _ _ _ (fun a _=>atom_debit a test a.algebraic)

theorem norm_count (ws : Records) : (normEntries ws).length=idealSlots ws := by
  unfold normEntries idealSlots
  rw [write_length]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  rw [write_length]
  unfold idealWordSlots
  simp only [List.length_map]

variable {N k : ℕ} [NeZero N] (F : Family N k)

theorem physical_row (j : FieldSlot k) (ws : Records) (b : Bool) :
    (emit F j ws b).length ≤ rationalSlots ws+2*idealSlots ws+F.probeCount j+3 := by
  simp only [emit,List.length_append,rawRational,List.length_map,rational_count,
    RetainedBitPreparation.ideal,RetainedBitPreparation.probe,List.length_ofFn,emittedNorm,norm_count,
    List.length_cons,List.length_nil]
  have q := ideal_count (RetainedBitPreparation.allowed F j) ws
  omega

private theorem sum_limit {X : Type*} (xs : List X) (f : X→ℕ) (c : ℕ)
    (bound : ∀ x∈xs,f x≤c) : (xs.map f).sum≤xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [add_comm (xs.length*c) c]
    exact Nat.add_le_add (bound x (List.mem_cons_self))
      (ih (fun y hy=>bound y (List.mem_cons_of_mem _ hy)))

private theorem map_mul_sum {X : Type*} (xs : List X) (f : X→ℕ) (c : ℕ) :
    (xs.map (fun w=>f w*c)).sum=(xs.map f).sum*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

theorem physical_row_uniform (j : FieldSlot k) (ws : Records) (b : Bool) (B : ℕ)
    (fits : ∀ w∈ws,∀ a∈w.2,a.rational.length≤B ∧ a.algebraic.length≤B) :
    (emit F j ws b).length≤wordAtoms ws*(3*B+2)+F.probeCount j+3 := by
  have rat : rationalSlots ws≤wordAtoms ws*(B+2) := by
    unfold rationalSlots wordAtoms
    rw [←map_mul_sum ws (fun w=>w.2.length) (B+2)]
    apply sum_map_mono
    intro w hw
    exact sum_limit w.2 _ _ (fun a ha=>by have h := (fits w hw a ha).1; omega)
  have ialg : idealSlots ws≤wordAtoms ws*B := by
    unfold idealSlots wordAtoms
    rw [←map_mul_sum ws (fun w=>w.2.length) B]
    apply sum_map_mono
    intro w hw
    exact sum_limit w.2 _ _ (fun a ha=>(fits w hw a ha).2)
  calc
    _ ≤ rationalSlots ws+2*idealSlots ws+F.probeCount j+3 := physical_row F j ws b
    _ ≤ wordAtoms ws*(B+2)+2*(wordAtoms ws*B)+F.probeCount j+3 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add rat (Nat.mul_le_mul_left _ ialg)) _) _
    _ = _ := by ring

theorem factor_length (Y : ℕ) (ps : SmallPart.Factors) (valid : SmallPart.verified Y ps) :
    ps.length<(SmallPart.value ps).size := by
  apply Nat.lt_size.mpr
  induction ps with
  | nil => rfl
  | cons h ps ih =>
    obtain ⟨p,e⟩ := h
    have vp := valid (p,e) (List.mem_cons_self)
    have pp : 2≤p^e := by
      calc
        2≤p := vp.1.1
        _ = p^1 := (pow_one _).symm
        _ ≤ p^e := Nat.pow_le_pow_right (vp.1.1.trans_lt' (by decide : 0<2)) vp.2.2
    rw [List.length_cons,pow_succ,SmallPart.value]
    exact Nat.mul_le_mul (ih (fun q hq=>valid q (List.mem_cons_of_mem _ hq))) pp |>.trans (by rw [mul_comm])

theorem physical_row_values (j : FieldSlot k) (ws : Records) (b : Bool) (B : ℕ)
    (fits : ∀ w∈ws,∀ a∈w.2,∃ y Y,SmallPart.verified y a.rational ∧ SmallPart.verified Y a.algebraic ∧
      SmallPart.value a.rational≤B ∧ SmallPart.value a.algebraic≤B) :
    (emit F j ws b).length≤wordAtoms ws*(3*B.size+2)+F.probeCount j+3 := by
  apply physical_row_uniform
  intro w hw a ha
  obtain ⟨y,Y,vr,vi,r,i⟩ := fits w hw a ha
  exact ⟨(factor_length y _ vr).le.trans (Nat.size_le_size r),
    (factor_length Y _ vi).le.trans (Nat.size_le_size i)⟩
end RetainedEmittedPrice
#print axioms RetainedEmittedPrice.physical_row_uniform
