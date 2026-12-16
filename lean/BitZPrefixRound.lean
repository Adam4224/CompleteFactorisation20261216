module

public import BitZPrefix
public import BitZScheduler

@[expose] public section

/-! Physical padding invariance across the ordered copies, the fallback
and the finite round horizon. -/
namespace BitZPrefix
open BitXHeap BitZClock BitZControl
open BitXCode (T)
open PrintedDovetailRound (allowance ids)
open BitZCopies (allot scan)
set_option maxHeartbeats 2400000

variable {c : T} {d : ℕ}

theorem active (ok : Works c d) (p : T) (N m k : ℕ) (x y : Word) (mem : RAM)
    (pos : 0 < N) (enough : allowance m k ≤ x.length) :
    activate c p d N m k (x++y) mem =
      let a := activate c p d N m k x mem
      {a with tail := a.tail++y} := by
  rw [wired ok _ _ _ _ _ _ pos,wired ok _ _ _ _ _ _ pos]
  exact slot _ _ _ _ _ _ _ _ enough

theorem copies (ok : Works c d) (p : T) (N m : ℕ) (js : List ℕ) (x y : Word) (mem : RAM)
    (pos : 0 < N) (enough : allot m js ≤ x.length) :
    scan c p d N m js (x++y) mem =
      let a := scan c p d N m js x mem
      {a with tail := a.tail++y} := by
  induction js generalizing x mem with
  | nil => rfl
  | cons j js ih =>
    let a := activate c p d N m j x mem
    have h := active_cost ok p N m j x mem pos
    have len : x.length ≤ a.tail.length + allowance m j := by
      have ht : a.tail = x.drop a.draws := h.2.2.2
      have le : a.draws ≤ allowance m j := h.2.1
      rw [ht,List.length_drop]; omega
    rw [show allot m (j::js) = allowance m j + allot m js by simp [allot]] at enough
    have eq := active ok p N m j x y mem pos (by omega)
    have tail := ih a.tail a.mem (by omega)
    simp only [scan,BitZControl.cost,eq]
    split
    · rfl
    · erw [tail]

theorem round (ok : Works c d) (p : T) (N m : ℕ) (x y : Word) (mem : RAM)
    (pos : 0 < N) (enough : 2^m ≤ x.length) :
    BitZRound.run c p d N m (x++y) mem =
      let a := BitZRound.run c p d N m x mem
      {a with tail := a.tail++y} := by
  have eq := copies ok p N m (ids m) x y mem pos (by have := BitZCopies.total m; omega)
  simp only [BitZRound.run,eq]
  split <;> rfl

theorem rounds (ok : Works c d) (p : T) (N i m : ℕ) (x y : Word) (mem : RAM)
    (pos : 0 < N) (enough : BitZSplit.need i m ≤ x.length) :
    BitZSplit.run c p d N i m (x++y) mem =
      let a := BitZSplit.run c p d N i m x mem
      {a with tail := a.tail++y} := by
  induction i generalizing m x mem with
  | zero => rfl
  | succ i ih =>
    let a := BitZRound.run c p d N m x mem
    rw [BitZSplit.need] at enough
    have len : x.length ≤ a.tail.length + 2^m := (BitZRound.same ok p N m x mem pos (by omega)).2.2
    have eq := round ok p N m x y mem pos (by omega)
    have tail := ih (m+1) a.tail a.mem (by omega)
    simp only [BitZSplit.run,eq]
    split
    · rfl
    · erw [tail]

end BitZPrefix
