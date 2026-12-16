module

public import BitTapeOrderSeedCheck

@[expose] public section

/-! Enter the lift only after the three congruences hold. The retained
input triple and unary fuel remain available to a caller inspecting
the next triple on a mismatch. -/
namespace BitTape.Order.Seed
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call init_exec mul_exec minus_exec plus_exec)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def liftLink : Link Slot Slot where
  toSlot i := match i.val with
    | 0 => some 0
    | 1 => some 1
    | 2 => some 14
    | 3 => some 12
    | 4 => some 13
    | 5 => some 15
    | 29 => some 29
    | _ => none
  fromSlot i := match i.val with
    | 0 => some 0
    | 1 => some 1
    | 14 => some 2
    | 12 => some 3
    | 13 => some 4
    | 15 => some 5
    | 29 => some 29
    | _ => none
  forward := by intro i j h; fin_cases i <;> cases h <;> rfl
  backward := by intro i j h; fin_cases i <;> cases h <;> rfl

def spin := ((((Lift.cp 8 12).seq (Lift.cp 3 13)).seq (Lift.cp 4 15)).seq
  (Lift.cp 5 29)).seq (liftLink.subcall (Lift.block Center.block))

def spun (m : Mem) (s : Lift.Triple) :=
  put (put (put m 12 (term s.1)) 13 (word s.2.1)) 15 (word s.2.2)

theorem fuel_le (A : ℕ) (l w c : Word) (t : ℕ) (s : Lift.Triple) :
    t+1 ≤ (iterateRun A l w c t s).2 := by
  induction t generalizing s with
  | zero => simp [iterateRun]
  | succ t ih =>
    have := ih (liftRun A l w c s).1
    simp only [iterateRun]
    omega

theorem spin_exec (A : ℕ) (l target : Word) (t : ℕ) (w y b c : Word)
    (pos : 0<l.length) (hw : w.length=l.length) (hy : y.length=l.length)
    (hb : b.length=l.length) (hc : c.length=l.length) :
    let m := checked (mem l target t w y b) c true
    let run := iterateRun A l w c t (2,y,b)
    spin.Exec m (spun m run.1)
      (4*(word l).length+2*l.length+3*(word y).length+3*(word b).length+18000*run.2+100) := by
  intro m run
  let m1 := put m 12 (term 2)
  let m2 := put m1 13 (word y)
  let m3 := put m2 15 (word b)
  let m4 := put m3 29 (Lift.fuel t)
  have r1 := Lift.cp_run 8 12 m (term 2)
  have r2 := Lift.cp_run 3 13 m1 (word y)
  have r3 := Lift.cp_run 4 15 m2 (word b)
  have r4 := Lift.cp_run 5 29 m3 (Lift.fuel t)
  have r5 := liftLink.subrun (m:=m4) (s:=spun m run.1)
    (Lift.exec Lift.center A l w c pos hw hc t (2,y,b) (show (0:ℤ)<2 by decide) hy hb)
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    (by intro i e; fin_cases i <;> first | rfl | cases e)
  have e : (term 2).length=3 := rfl
  have u : (Lift.fuel t).length=t := List.length_replicate
  have z := fuel_le A l w c t (2,y,b)
  apply ((((r1.seq r2).seq r3).seq r4).seq r5).mono
  unfold run Lift.price
  omega

def branch : Block Slot :=
  ((spin.seq (call (Lift.mapCoeff Center.block) 12 13 16)).seq (call Stream.scale 8 16 17)).seq
    (Lift.plus 1 17 7)

def output (m : Mem) (r : L) := put m 7 r

def branchEnd (m : Mem) (s : Lift.Triple) (root twice a : Word) :=
  output (put (put (spun m s) 16 (word root)) 17 (word twice)) (word a)

def branchState (A : ℕ) (l target : Word) (t : ℕ) (w y b : Word) :=
  let c := deltaQuot A l target w
  let m := checked (mem l target t w y b) c true
  let s := (iterateRun A l w c t (2,y,b)).1
  let root := (centerRun A s.1 s.2.1).1
  let twice := (scaleRun A 2 root).1
  branchEnd m s root twice (addRun A w twice).1

theorem branch_exec (A : ℕ) (l target : Word) (t : ℕ) (w y b : Word)
    (pos : 0<l.length) (ht : target.length=l.length) (hw : w.length=l.length)
    (hy : y.length=l.length) (hb : b.length=l.length) :
    branch.Exec (checked (mem l target t w y b) (deltaQuot A l target w) true)
      (branchState A l target t w y b)
      (20000*(branchRun A l target t w y b).2+10*(checkRun A l target w y b).2+150) := by
  let ww := multiplyRun A l w w
  let delta := subRun A target ww.1
  let c := quotientRun A 4 delta.1
  let run := iterateRun A l w c.1 t (2,y,b)
  let root := centerRun A run.1.1 run.1.2.1
  let twice := scaleRun A 2 root.1
  let res := addRun A w twice.1
  have hc : c.1.length=l.length := by
    unfold c delta ww
    simp only [quotient_value,coefficientDiv,List.length_map,sub_value,sub,add_length,
      scale,multiply_value,multiply_length l w w pos,ht,max_self]
  have hv := Lift.iter_valid A l w c.1 pos t (2,y,b) (show (0:ℤ)<2 by decide) hy hb
  have hq : 0<run.1.1 := hv.1
  have hr : run.1.2.1.length = l.length := hv.2.1
  have htwice : twice.1.length=l.length := by
    unfold twice root
    simp only [scale_value,scale,center_value,coefficientMod,List.length_map,hr]
  let m := checked (mem l target t w y b) c.1 true
  let m1 := spun m run.1
  let m2 := put m1 16 (word root.1)
  let m3 := put m2 17 (word twice.1)
  have r1 := spin_exec A l target t w y b c.1 pos hw hy hb hc
  have r2 := store (Lift.center_exec Lift.center A run.1.1 hq run.1.2.1) 12 13 16 m1
  have r3 := store (Stream.scale_exec A 2 root.1) 8 16 17 m2
  have r4 := plus_exec A w twice.1 (hw.trans htwice.symm) 1 17 7 m3
  have aux := (((r1.seq r2).seq r3).seq r4)
  have py : y≠[] := by intro e; simp [e] at hy; omega
  have pw : w≠[] := by intro e; simp [e] at hw; omega
  have pb : b≠[] := by intro e; simp [e] at hb; omega
  have leY := Stream.multiply_lengths A l y y pos py py
  have leB := Stream.multiply_lengths A l w b pos pw pb
  have wgt : 16*(l.length+1) ≤ 16*(A+1)*(l.length+1) := Nat.mul_le_mul_right _ (by omega)
  have limit : 3*(word y).length+3*(word b).length+2*l.length+4*(word l).length ≤
      10*(checkRun A l target w y b).2 := by
    simp only [checkRun]
    omega
  apply aux.mono
  change 4*(word l).length+2*l.length+3*(word y).length+3*(word b).length+18000*run.2+100+
    1+((3*12+1)*root.2+5)+1+(2*twice.2+5)+1+(7*res.2+17) ≤
    20000*(ww.2+delta.2+c.2+run.2+root.2+twice.2+res.2)+10*(checkRun A l target w y b).2+150
  omega

end BitTape.Order.Seed
#print axioms BitTape.Order.Seed.branch_exec
