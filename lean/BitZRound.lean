module

public import BitZCopies
public import BitZFallback

@[expose] public section

/-! Round simulation. On a hit no later slot or fallback is executed.
The trial division cursor is implicit in the round counter. -/
namespace BitZRound
open BitXCode (T)
open BitXHeap BitZClock BitZCopies
open BitZTrial (trial position)
open PrintedDovetailRound (ids fallback)
open FairStoppedSuffix
set_option maxHeartbeats 2400000

def cost (N m : ℕ) := (trial N m).2.price 32 (BitZTrial.width N m)

def run (c p : T) (d N m : ℕ) (w : Word) (ram : RAM) : BitZCopies.Output :=
  let a := scan c p d N m (ids m) w ram
  if a.result.isSome then a
  else {a with result := (trial N m).1.map value, charge := a.charge + cost N m}

noncomputable def model (p : T) (N m : ℕ) :=
  PrintedDovetailRound.round N m (FixedProgramDovetail.slot (BitZUnit.epoch p N) m) (position m)

variable {c : T} {d : ℕ}

theorem same (ok : Works c d) (p : T) (N m : ℕ) (w : Word) (ram : RAM)
    (pos : 0 < N) (bits : 2^m ≤ w.length) :
    let a := run c p d N m w ram
    (∃ x, (model p N m).read w = some (x,a.tail) ∧ a.result = x.map Subtype.val) ∧
      (a.result = none → PrintedDovetailExecution.next N m (position m) = position (m+1)) ∧
      w.length ≤ a.tail.length + 2^m := by
  obtain ⟨_,h⟩ := all_slots ok
  obtain ⟨⟨x,read,ans⟩,le,_⟩ := h p N m w ram pos bits
  have eq := BitZTrial.returned N m
  unfold run model PrintedDovetailRound.round PrintedDovetailRound.first
  unfold reader at read
  dsimp only
  cases x with
  | some x =>
    simp only [ans,Option.map_some,Option.isSome_some,ite_true]
    refine ⟨⟨some x,?_,rfl⟩,by simp,le⟩
    rw [Reader.execute_bind,read]
    rfl
  | none =>
    simp only [ans,Option.map_none,Option.isSome_none,Bool.false_eq_true,ite_false]
    refine ⟨⟨(fallback N (2^m) (position m)).1,?_,eq.1⟩,?_,le⟩
    · rw [Reader.execute_bind,read]; rfl
    · intro miss
      apply eq.2
      rw [eq.1] at miss
      simpa only [Option.map_eq_none_iff] using miss

theorem cost_le (N m : ℕ) :
    let v := N.size+m+2
    cost N m ≤ 2^m * (2*((v+2)*(8*sweepMax 32 v))) := by
  refine (BitZTrial.trial_eq N m).2.2.trans ?_
  dsimp only [BitZTrial.width]
  rw [← Nat.mul_assoc (2^m) 2]
  exact Nat.mul_le_mul_right _ (by have h : 0 < 2^m := Nat.pow_pos (by decide); omega)

open BitYFeasible

def fits (c : T) (d s : ℕ) := ∀ (p : T) (N m : ℕ) (w : Word) (ram : RAM), 0 < N →
  (run c p d N m w ram).charge ≤ PrintedDovetailPrice.budget N.size s m

theorem polynomial (e : ℕ) :
    ∃ s : ℕ, ∀ n : ℕ, 0 < n →
      (n+2)^e + 2*((n+2+2)*(8*sweepMax 32 (n+2))) ≤ (n+1)^s := by
  have base := Small.scale (w:=fun n : ℕ => n)
  have a := base.add (.const 2)
  have sweep := (local_prices 32 a).1
  obtain ⟨k,le⟩ := (a.pow e).add
    ((Small.const 2).mul ((a.add (.const 2)).mul ((Small.const 8).mul sweep)))
  refine ⟨2*k,fun n pos => ?_⟩
  rw [pow_mul]
  exact (le n).trans (Nat.pow_le_pow_left (by nlinarith) _)

theorem budget (ok : Works c d) : ∃ s : ℕ, fits c d s := by
  obtain ⟨e,h⟩ := BitZControl.uniform_slot ok
  obtain ⟨s,hs⟩ := polynomial e
  refine ⟨s,fun p N m w ram pos => ?_⟩
  have ids_le : ∀ j ∈ ids m, j ≤ m := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mp hk
  have le := price_scan (fun k hk w ram => h p N m k w ram pos hk) _ ids_le w ram
  have cap : allot m (ids m) ≤ 2^m := (Nat.le_succ _).trans_eq (total m)
  have slots := le.trans (Nat.mul_le_mul_right _ cap)
  have fee := Nat.add_le_add slots (cost_le N m)
  rw [← Nat.mul_add] at fee
  have size := Nat.size_pos.mpr pos
  have bound := fee.trans (Nat.mul_le_mul_left _ (hs (N.size+m) (by omega)))
  unfold PrintedDovetailPrice.budget
  rw [show 1+N.size+m = N.size+m+1 by omega,run]
  split
  · exact (Nat.le_add_right _ _).trans bound
  · exact bound

end BitZRound

set_option linter.hashCommand false in
#print axioms BitZRound.same
set_option linter.hashCommand false in
#print axioms BitZRound.budget
