module

public import BitZRound

@[expose] public section

/-! The splitter carries the same stream across all slots and rounds.
The horizon bounds here size a comparison word only. No tape is
generated or reserved in advance. -/
namespace BitZSplit
open BitXCode (T)
open BitXHeap BitZClock
open BitZTrial (position)
open PrintedDovetailExecution (Return)
open FairStoppedSuffix
open BitZRound (fits)
set_option maxHeartbeats 2800000

def need : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,m => 2^m + need n (m+1)

def run (c p : T) (d N : ℕ) : ℕ → ℕ → Word → RAM → BitZCopies.Output
  | 0,_,w,ram => ⟨none,w,ram,0⟩
  | i+1,m,w,ram =>
    let a := BitZRound.run c p d N m w ram
    if a.result.isSome then a
    else
      let b := run c p d N i (m+1) a.tail a.mem
      {b with charge := a.charge + b.charge}

noncomputable def model (p : T) (s N i m : ℕ) :=
  PrintedDovetailExecution.run (BitFactoringProgram.slots (BitZUnit.epoch p) N)
    (PrintedDovetailPrice.budget N.size s) i m (position m)

variable {c : T} {d s : ℕ}

theorem simulation (ok : Works c d) (room : fits c d s) (p : T)
    (N i m : ℕ) (w : Word) (ram : RAM) (pos : 0 < N) (bits : need i m ≤ w.length) :
    let a := run c p d N i m w ram
    ∃ x : Return N, (model p s N i m).read w = some (x,a.tail) ∧
      a.result = x.1.map Subtype.val ∧ a.charge ≤ x.2 ∧ w.length ≤ a.tail.length + need i m := by
  induction i generalizing m w ram with
  | zero => exact ⟨(none,0),rfl,rfl,le_rfl,le_rfl⟩
  | succ i ih =>
    rw [need] at bits
    let a := BitZRound.run c p d N m w ram
    let fee := PrintedDovetailPrice.budget N.size s m
    have cost : a.charge ≤ fee := room p N m w ram pos
    obtain ⟨⟨x,hx,ans⟩,next,space⟩ := BitZRound.same ok p N m w ram pos (by omega)
    change a.result = _ at ans
    change w.length ≤ a.tail.length + 2^m at space
    have read : (PrintedDovetailRound.round N m
      (BitFactoringProgram.slots (BitZUnit.epoch p) N m) (position m)).read w =
      some (x,a.tail) := hx
    unfold model
    rw [run,PrintedDovetailExecution.run]
    dsimp only
    cases x with
    | some x =>
      have stop : a.result.isSome = true := by rw [ans]; rfl
      erw [ite_eq_left stop]
      refine ⟨(some x,fee),?_,ans,cost,?_⟩
      · rw [Reader.execute_bind,read]; rfl
      · rw [need]
        exact space.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    | none =>
      have no : a.result.isSome ≠ true := by rw [ans]; simp
      have restart := next ans
      obtain ⟨y,obs,res,le,remaining⟩ := ih (m+1) a.tail a.mem (by omega)
      erw [ite_eq_right no]
      refine ⟨(y.1,fee+y.2),?_,res,Nat.add_le_add cost le,?_⟩
      · rw [Reader.execute_bind,read]
        dsimp only
        rw [restart,Reader.execute_bind]
        unfold model at obs
        rw [obs]
        rfl
      · change w.length ≤ (run c p d N i (m+1) a.tail a.mem).tail.length + need (i+1) m
        rw [need]
        omega

end BitZSplit

set_option linter.hashCommand false in
#print axioms BitZSplit.simulation
