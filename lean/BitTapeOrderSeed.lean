module

public import BitTapeOrderSeedSpin
public import BitTapeOrderSeedCompare

@[expose] public section

/-! Verify the lifted candidate by squaring in the original order.
Only the output of an exact match survives the final sweep. -/
namespace BitTape.Order.Seed
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call init_exec mul_exec minus_exec plus_exec)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

theorem compare_length (A : ℕ) (p q : Word) (h : p.length=q.length) :
    (word p).length+(word q).length+1 ≤ compareTicks A p q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [compareTicks]
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      have sub := ih q (by simpa using h)
      have le := Stream.add_base A x y
      simp only [compareTicks,Stream.word_cons,List.length_append,Stream.record_length]
      omega

def verify :=
  ((Lift.mul 7 7 18).seq (Lift.cp 2 19)).seq (call Compare.block 7 18 19)

theorem verify_run (A : ℕ) (l target a : Word) (pos : 0<l.length)
    (ht : target.length=l.length) (ha : a.length=l.length)
    (m : Mem) (hl : m 0=word l := by rfl) (ht' : m 2=word target := by rfl)
    (ha' : m 7=word a := by rfl) (h₁ : m 18=[] := by rfl) (h₂ : m 19=[] := by rfl) :
    let sq := multiplyRun A l a a
    verify.Exec m (output m (result (if sq.1=target then some a else none)))
      (38*sq.2+4*compareTicks A sq.1 target+15) := by
  intro sq
  let m1 := put m 18 (word sq.1)
  let m2 := put m1 19 (word target)
  let finish := output m (result (if sq.1=target then some a else none))
  have s1 := mul_exec A l a a pos ha ha 7 7 18 m (by decide) (by decide) hl ha' ha' h₁
  have s2 := Lift.cp_run 2 19 m1 (word target) (by decide)
    (by simp [m1,put,ht']) (by simp [m1,put,h₂])
  have s3 := Lift.call_run (Compare.exec a sq.1 target) 7 18 19 m2 finish (by decide)
    (by simp [m2,m1,put,ha']) (by simp [m2,m1,put]) (by simp [m2,put])
    (by simp [finish,output,put]) (by simp [finish,output,put,h₁]) (by simp [finish,output,put,h₂])
    (by intro i p q r; simp [finish,output,m2,m1,put,p,q,r])
  have ne : a≠[] := by intro e; simp [e] at ha; omega
  have size : (word a).length+(word a).length+(word l).length+2 ≤ 2*sq.2 :=
    Stream.multiply_lengths A l a a pos ne ne
  have hs : sq.1.length=l.length := by unfold sq;rw [multiply_value];exact multiply_length _ _ _ pos
  have cmp := compare_length A sq.1 target (hs.trans ht.symm)
  apply ((s1.seq s2).seq s3).mono
  change 36*sq.2+5+1+_+1+_ ≤ _
  omega

def accepted := (branch.seq verify).seq (tick 6 .pop)
def preserve (i : Slot) := decide (i.val < 6 ∨ i.val = 7)
def routine := (check.seq (accepted.loop 6)).seq (Sweep.program preserve)

theorem routine_exec (A : ℕ) (l target : Word) (t : ℕ) (w y b : Word)
    (pos : 0<l.length) (ht : target.length=l.length) (hw : w.length=l.length)
    (hy : y.length=l.length) (hb : b.length=l.length) :
    routine.Exec (mem l target t w y b)
      (output (mem l target t w y b) (result (seedRun A l target t w y b).1))
      (5000000*(seedRun A l target t w y b).2) := by
  let m := mem l target t w y b
  have blank : ∀ i, preserve i=false → (m i).length ≤ 0 := by
    intro i h; fin_cases i <;> first | exact absurd h (by decide) | exact le_rfl
  have checkOne := check_exec A l target t w y b pos ht hw hy hb
  rw [seedRun]
  cases e : (checkRun A l target w y b).1 with
  | false =>
    rw [e] at checkOne
    have g := checkOne.seq (Block.exit accepted (i:=6) rfl)
    have finish : Sweep.retain preserve (checked m (deltaQuot A l target w) false) = output m [] := by
      funext i; fin_cases i <;> rfl
    apply (g.sweep preserve blank finish).mono
    simp only [Bool.false_eq_true,ite_false]
    omega
  | true =>
    rw [e] at checkOne
    let a := branchRun A l target t w y b
    let sq := multiplyRun A l a.1 a.1
    let r := result (if sq.1=target then some a.1 else none)
    let x := checked m (deltaQuot A l target w) true
    let y₁ := branchState A l target t w y b
    let y₂ := output y₁ r
    have ha : a.1.length=l.length := by
      unfold a; rw [branch_value]
      exact (LiteralPublicRootLift.word_branch l target w y b pos ht hw hy hb t).1
    have s1 := branch_exec A l target t w y b pos ht hw hy hb
    have s2 := verify_run A l target a.1 pos ht ha y₁
    have s3 := Lift.tick_run 6 y₂ .pop [.mark]
    have body := (s1.seq s2).seq s3
    have ne : x 6 ≠ [] := by intro h; cases h
    have loop := body.iter ne (Block.exit accepted (i:=6) rfl)
    have finish : Sweep.retain preserve (put y₂ 6 (Cmd.pop.act [.mark])) = output m r := by
      funext i; fin_cases i <;> rfl
    apply ((checkOne.seq loop).sweep preserve blank finish).mono
    simp only [ite_true]
    let fee := (checkRun A l target w y b).2
    change 2*(200*fee+1+(20000*a.2+10*fee+150+1+(38*sq.2+4*compareTicks A sq.1 target+15)+1+1+2+1))+0+2 ≤
      5000000*(fee+a.2+sq.2+compareTicks A sq.1 target+(A+1))
    omega

def ports : Link Slot Port where
  toSlot i := match i.val with
    | 0 => some .low
    | 1 => some .w
    | 2 => some .target
    | 3 => some .y
    | 4 => some .b
    | 5 => some .fuel
    | 7 => some .out
    | _ => none
  fromSlot
    | .low => some 0
    | .w => some 1
    | .target => some 2
    | .y => some 3
    | .b => some 4
    | .fuel => some 5
    | .out => some 7
  forward := by intro i j h; fin_cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block := ports.subcall routine

theorem exec (A : ℕ) (l target : Word) (t : ℕ) (w y b : Word)
    (pos : 0<l.length) (ht : target.length=l.length) (hw : w.length=l.length)
    (hy : y.length=l.length) (hb : b.length=l.length) :
    block.Exec (setup l target t w y b none)
      (setup l target t w y b (seedRun A l target t w y b).1)
      (5000000*(seedRun A l target t w y b).2) := by
  apply ports.subrun (routine_exec A l target t w y b pos ht hw hy hb)
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i h; cases i <;> cases h

end BitTape.Order.Seed
#print axioms BitTape.Order.Seed.exec
