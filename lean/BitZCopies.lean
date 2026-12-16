module

public import BitZControlPrice

@[expose] public section

/-! Try the slot labels from left to right. Reset from the previous
scratch RAM, pass the current suffix and skip all later slots on a hit. -/
namespace BitZCopies
open BitXCode (T)
open BitXHeap BitZClock BitZControl
open PrintedDovetailRound (allowance ids Factor)
open FairStoppedSuffix
set_option maxHeartbeats 2600000

def allot (m : ℕ) (js : List ℕ) := (js.map (allowance m)).sum

theorem total (m : ℕ) : allot m (ids m) + 1 = 2^m := by
  have aux (i : ℕ) : allot m (ids i) =
      ∑ j ∈ Finset.range i, allowance m (j+1) := by
    induction i with
    | zero => simp [ids,allot]
    | succ i ih =>
      rw [Finset.sum_range_succ,← ih]
      simp [allot,ids,List.range_succ]
  rw [aux]
  exact PrintedDovetailRound.total m

structure Output where
  result : Option ℕ
  tail : Word
  mem : RAM
  charge : ℕ

def scan (c p : T) (d N m : ℕ) : List ℕ → Word → RAM → Output
  | [],w,ram => ⟨none,w,ram,0⟩
  | k::ks,w,ram =>
    let a := activate c p d N m k w ram
    let t := BitZControl.cost c p d N m k w ram
    if a.result.isSome then ⟨a.result,a.tail,a.mem,t⟩
    else
      let b := scan c p d N m ks a.tail a.mem
      {b with charge := t+b.charge}

noncomputable def reader (p : T) (N m : ℕ) (js : List ℕ) :=
  PrintedDovetailRound.copies (FixedProgramDovetail.slot (BitZUnit.epoch p N) m) js

variable {c : T} {d : ℕ}

theorem exact_scan (ok : Works c d) (p : T) (N m : ℕ) (js : List ℕ)
    (w : Word) (ram : RAM) (pos : 0 < N) (enough : allot m js ≤ w.length) :
    let z := scan c p d N m js w ram
    (∃ x, (reader p N m js).read w = some (x,z.tail) ∧ z.result = x.map Subtype.val) ∧
      w.length ≤ z.tail.length + allot m js := by
  induction js generalizing w ram with
  | nil => exact ⟨⟨none,rfl,rfl⟩,le_rfl⟩
  | cons k ks ih =>
    let a := activate c p d N m k w ram
    have e : allot m (k::ks) = allowance m k + allot m ks := by simp [allot]
    rw [e] at enough ⊢
    have h := active_cost ok p N m k w ram pos
    have length : w.length ≤ a.tail.length + allowance m k := by
      have tail : a.tail = w.drop a.draws := h.2.2.2
      have le : a.draws ≤ allowance m k := h.2.1
      rw [tail,List.length_drop]
      omega
    obtain ⟨x,read,ans⟩ := exact_slot ok p N m k w ram pos (by omega)
    rw [scan]
    unfold reader
    rw [PrintedDovetailRound.copies,PrintedDovetailRound.first]
    dsimp only
    cases x with
    | some v =>
      have yes : a.result.isSome = true := by rw [show a.result = _ from ans]; rfl
      erw [ite_eq_left yes]
      refine ⟨⟨some v,?_,ans⟩,length.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      rw [Reader.execute_bind,read]; rfl
    | none =>
      have no : a.result.isSome ≠ true := by rw [show a.result = _ from ans]; simp
      obtain ⟨⟨y,recRead,recAns⟩,le⟩ := ih a.tail a.mem (by omega)
      erw [ite_eq_right no]
      refine ⟨⟨y,?_,recAns⟩,?_⟩
      · rw [Reader.execute_bind,read]; exact recRead
      · change w.length ≤ (scan c p d N m ks a.tail a.mem).tail.length + _
        omega

theorem price_scan {p : T} {N m u : ℕ}
    (price : ∀ k ≤ m, ∀ w ram, BitZControl.cost c p d N m k w ram ≤ allowance m k*u)
    (js : List ℕ) (le : ∀ k ∈ js, k ≤ m) (w : Word) (ram : RAM) :
    (scan c p d N m js w ram).charge ≤ allot m js * u := by
  induction js generalizing w ram with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    have e : allot m (k::ks) = allowance m k + allot m ks := by simp [allot]
    have h := price k (le k (by simp)) w ram
    have tail := ih (fun i hi => le i (List.mem_cons_of_mem _ hi))
    rw [scan,e,Nat.add_mul]
    dsimp only
    split
    · exact h.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add h (tail _ _)

theorem all_slots (ok : Works c d) :
    ∃ e : ℕ, ∀ (p : T) (N m : ℕ) (w : Word) (ram : RAM), 0 < N → 2^m ≤ w.length →
      let z := scan c p d N m (ids m) w ram
      (∃ x, (reader p N m (ids m)).read w = some (x,z.tail) ∧ z.result = x.map Subtype.val) ∧
      w.length ≤ z.tail.length + 2^m ∧ z.charge ≤ 2^m * (N.size+m+2)^e := by
  obtain ⟨e,h⟩ := uniform_slot ok
  refine ⟨e,fun p N m w ram pos enough => ?_⟩
  have bound : allot m (ids m) ≤ 2^m := (Nat.le_succ _).trans_eq (total m)
  obtain ⟨eq,le⟩ := exact_scan ok p N m _ w ram pos (bound.trans enough)
  have ids_le : ∀ j ∈ ids m, j ≤ m := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mp hk
  exact ⟨eq,le.trans (Nat.add_le_add_left bound _),
    (price_scan (fun k hk w ram => h p N m k w ram pos hk) _ ids_le w ram).trans
      (Nat.mul_le_mul_right _ bound)⟩

end BitZCopies

set_option linter.hashCommand false in
#print axioms BitZCopies.all_slots
