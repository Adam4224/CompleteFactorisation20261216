module

public import BitXCursorHeapMount

@[expose] public section

/-! The wrapper converts input digit nodes to binary-tree lists. A tail
handle permits appending a reached fair bit without rescanning earlier bits. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree BitXCode

inductive RawWord (m : BitXHeap.Heap) (top : ℕ) : Word → ℕ → Prop where
  | nil : RawWord m top [] 0
  | cons {b bs i} (pos : 0 < i) (le : i ≤ top) (bit : (m i).bit = b)
      (tail : RawWord m top bs ((m i).link false)) : RawWord m top (b :: bs) i

theorem RawWord.zero {m : BitXHeap.Heap} {top i : ℕ} (h : RawWord m top [] i) : i = 0 := by
  cases h
  rfl

theorem RawWord.uncons {m : BitXHeap.Heap} {top i : ℕ} {b : Bool} {xs : Word}
    (h : RawWord m top (b::xs) i) :
    0 < i ∧ (m i).bit = b ∧ RawWord m top xs ((m i).link false) := by
  cases h with
  | cons p _ bit rest => exact ⟨p,bit,rest⟩

theorem RawWord.mono {m q : BitXHeap.Heap} {top t : ℕ} {xs : Word} {i : ℕ}
    (h : RawWord m top xs i) (le : top ≤ t) (same : ∀ j ≤ top, q j = m j) :
    RawWord q t xs i := by
  induction h with
  | nil => exact .nil
  | cons pos room bit _ ih =>
    refine .cons pos (room.trans le) ((congrArg Node.bit (same _ room)).trans bit) ?_
    rwa [same _ room]

theorem install_raw (m : BitXHeap.Heap) (top : ℕ) (xs : Word) :
    let (a,t,q) := install logical m top xs
    RawWord q t xs a ∧ top ≤ t ∧ ∀ j ≤ top, q j = m j := by
  induction xs with
  | nil => exact ⟨.nil,le_rfl,fun _ _ => rfl⟩
  | cons b xs ih =>
    obtain ⟨a,t,q,h⟩ : ∃ a t q, install logical m top xs = (a,t,q) := ⟨_,_,_,rfl⟩
    rw [h] at ih
    obtain ⟨hh,le,same⟩ := ih
    simp only [install]
    rw [h]
    simp only [logical]
    let cell : Node ℕ := ⟨b,fun side => if side then 0 else a⟩
    have mem (j : ℕ) (hj : j ≤ t) : Function.update q (t+1) cell j = q j :=
      Function.update_of_ne (show j ≠ t+1 by omega) ..
    refine ⟨.cons (Nat.succ_pos _) (le_refl _) ?_ ?_,le.trans (Nat.le_succ _),
      fun j hj => (mem j (hj.trans le)).trans (same j hj)⟩
    · simp
    · simpa [cell] using hh.mono (Nat.le_succ t) mem

def bitPtr (one : ℕ) (b : Bool) : ℕ := if b then one else 0

@[simp] theorem bits_nil : T.bits [] = .nil := rfl
@[simp] theorem bits_cons (b : Bool) (bs : Word) : T.bits (b::bs) = .pair (T.bit b) (T.bits bs) := rfl

theorem bit_rep {m : BitXHeap.Heap} {t one : ℕ} (h : Rep m t (T.bit true) one) (b : Bool) :
    Rep m t (T.bit b) (bitPtr one b) := by
  cases b
  · exact .nil
  · exact h

/-- All list cells follow each other in allocation order. In particular,
updating the last cell leaves each earlier cell intact. The boolean tag is
allocated before the list cells. -/
inductive Spine (m : BitXHeap.Heap) (base top one : ℕ) : Word → ℕ → ℕ → Prop where
  | nil : Spine m base top one [] 0 0
  | last {b i} (base_lt : base < i) (le : i ≤ top)
      (left : (m i).link false = bitPtr one b) (right : (m i).link true = 0) :
      Spine m base top one [b] i i
  | more {b bs i v tail} (base_lt : base < i) (le : i ≤ top) (later : i < v)
      (left : (m i).link false = bitPtr one b) (right : (m i).link true = v)
      (rest : Spine m base top one bs v tail) :
      Spine m base top one (b::bs) i tail

theorem Spine.empty {m : BitXHeap.Heap} {base top one i z : ℕ}
    (h : Spine m base top one [] i z) : i = 0 ∧ z = 0 := by
  cases h
  exact ⟨rfl,rfl⟩

theorem Spine.first_le_last {m : BitXHeap.Heap} {base top one i z : ℕ} {bs : Word}
    (h : Spine m base top one bs i z) : i ≤ z := by
  induction h with
  | nil | last => exact le_rfl
  | more _ _ later _ _ _ ih => exact later.le.trans ih

theorem Spine.last_le {m : BitXHeap.Heap} {base top one i z : ℕ} {bs : Word}
    (h : Spine m base top one bs i z) : z ≤ top := by
  induction h with
  | nil => exact Nat.zero_le _
  | last _ le _ _ => exact le
  | more _ _ _ _ _ _ ih => exact ih

theorem Spine.last_pos {m : BitXHeap.Heap} {base top one i z : ℕ} {b : Bool} {bs : Word}
    (h : Spine m base top one (b::bs) i z) : base < z := by
  cases h with
  | last hh _ _ _ => exact hh
  | more hh _ later _ _ rest => exact (hh.trans later).trans_le rest.first_le_last

theorem Spine.mono {m q : BitXHeap.Heap} {base top t one i z : ℕ} {bs : Word}
    (h : Spine m base top one bs i z) (le : top ≤ t)
    (same : ∀ j, base < j → j ≤ top → q j = m j) :
    Spine q base t one bs i z := by
  induction h with
  | nil => exact .nil
  | last low hi a b =>
    exact .last low (hi.trans le) (by rwa [same _ low hi]) (by rwa [same _ low hi])
  | more low hi later a b _ ih =>
    exact .more low (hi.trans le) later (by rwa [same _ low hi]) (by rwa [same _ low hi]) ih

theorem Spine.rep {m : BitXHeap.Heap} {base top one i z : ℕ} {bs : Word}
    (h : Spine m base top one bs i z) (tag : Rep m top (T.bit true) one) :
    Rep m top (T.bits bs) i := by
  induction h with
  | nil => exact .nil
  | last low hi a b =>
    exact .pair (Nat.zero_lt_of_lt low) hi (a ▸ bit_rep tag _) (b ▸ Rep.nil)
  | more low hi _ a b _ ih =>
    exact .pair (Nat.zero_lt_of_lt low) hi (by rw [a]; exact bit_rep tag _) (b ▸ ih)

theorem Spine.append_bit {m q : BitXHeap.Heap} {base top one i z j : ℕ} {bs : Word} {b : Bool}
    (h : Spine m base top one bs i z) (nonempty : z ≠ 0) (new : top < j)
    (unchanged : ∀ v ≤ top, v ≠ z → q v = m v)
    (same_bit : (q z).link false = (m z).link false) (join : (q z).link true = j)
    (new_bit : (q j).link false = bitPtr one b) (ends : (q j).link true = 0) :
    Spine q base j one (bs++[b]) i j := by
  have singleton : Spine q base j one [b] j j := by
    have base_lt : base < z := by cases bs with
      | nil => cases h; contradiction
      | cons d ds => exact h.last_pos
    exact .last ((base_lt.trans_le h.last_le).trans new) le_rfl new_bit ends
  induction h with
  | nil => contradiction
  | last low hi x y =>
    exact .more low (hi.trans new.le) (hi.trans_lt new) (same_bit.trans x) join singleton
  | @more _ _ i _ last low hi later x y rest ih =>
    have ne : i ≠ last := ne_of_lt (later.trans_le rest.first_le_last)
    exact .more low (hi.trans new.le) later (by rwa [unchanged _ hi ne])
      (by rwa [unchanged _ hi ne]) (ih nonempty unchanged same_bit join)

def emitWord (b : ℕ) (xs : Word) : Output := xs.reverse.foldl Output.push (Output.blank b)

@[simp]
theorem encode_zero (b : ℕ) : encode b 0 = List.replicate b false := by
  induction b with
  | zero => rfl
  | succ b ih => simp [encode,ih,List.replicate_succ]

theorem emitWord_exact (b : ℕ) (xs : Word) (room : xs.length ≤ b) :
    emitWord b xs = ⟨xs ++ List.replicate (b-xs.length) false,b-xs.length,false⟩ := by
  induction xs with
  | nil => simp [emitWord,Output.blank]
  | cons x xs ih =>
    have ih' := ih (Nat.le_of_succ_le room)
    rw [emitWord,List.reverse_cons,List.foldl_append]
    change Output.push (emitWord b xs) x = _
    rw [ih']
    have pos : b-xs.length = (b-(x::xs).length)+1 := by simp only [List.length_cons] at room ⊢; omega
    rw [pos]
    simp only [Output.push,List.length_append,List.length_replicate,List.replicate_succ,List.length_cons,List.cons_append]
    congr 1
    have dim : xs.length + (b - (x :: xs).length + 1) = b := by
      simp only [List.length_cons] at room ⊢; omega
    simp only [List.length_cons] at dim
    rw [dim]
    let digits := x :: (xs ++ List.replicate (b - (x :: xs).length) false)
    have zero_tail (n : ℕ) : false :: List.replicate n false = List.replicate n false ++ [false] := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (List.cons false) ih
    rw [zero_tail,← List.append_assoc,← List.cons_append]
    have len : digits.length = b := by
      dsimp only [digits]
      simp only [List.length_cons,List.length_append,List.length_replicate] at room ⊢; omega
    refine (congrArg (fun m => (digits++[false]).take m) len.symm).trans ?_
    rw [List.take_left]
    rfl

@[simp]
theorem value_zeros (b : ℕ) : value (List.replicate b false) = 0 := by
  induction b with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem emitWord_factor {N d : ℕ} (good : Safe N d) :
    (emitWord N.size (encode d.size d)).finish (encode N.size N) = some d := by
  have len : (encode d.size d).length ≤ N.size := by
    rw [encode_length]
    exact Nat.size_le_size good.2.1.le
  rw [emitWord_exact _ _ len]
  have fits : (⟨encode d.size d ++ List.replicate (N.size-(encode d.size d).length) false,
      N.size-(encode d.size d).length,false⟩ : Output).Fits (encode N.size N).length := by
    simp [Output.Fits]
    exact Nat.add_sub_of_le (by simpa only [encode_length] using len)
  apply (Output.finish_iff fits).mpr
  simp only [value_append,value_zeros,mul_zero,add_zero,value_encode (Nat.lt_size_self _),true_and]
  exact good

end BitXCursor.Heap
