module

public import BitTapeOrderSeedBank
public import BitTapeOrderDivides
public import BitTapeOrderLiftReady

@[expose] public section

/-! Check all three seed congruences on the supplied canonical tapes.
The quotient and a two are retained for the positive branch. The unary
lift count is not inspected or copied by this check. -/
namespace BitTape.Order.Seed
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call init_exec mul_exec minus_exec plus_exec)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def mem (l target : Word) (t : ℕ) (w y b : Word) : Mem :=
  put (put (put (put (put (put (fun _ => []) 0 (word l)) 1 (word w)) 2 (word target))
    3 (word y)) 4 (word b)) 5 (Lift.fuel t)

def mark (b : Bool) : L := if b then [.mark] else []
def checked (m : Mem) (c : Word) (b : Bool) := put (put (put m 8 (term 2)) 14 (word c)) 6 (mark b)
def deltaQuot (A : ℕ) (l target w : Word) :=
  (quotientRun A 4 (subRun A target (multiplyRun A l w w).1).1).1

def flagRule : Rule Slot Cell Bool
  | false,v =>
    let test := v 15 == some (.bit true) && v 20 == some (.bit true) && v 23 == some (.bit true)
    (true,fun i => if i=6 then (if test then .push .mark else .stay) else .stay)
  | true,_ => (true,fun _ => .stay)

def flag := (Sweep.identity Slot).call flagRule false true (fun _ => rfl)

theorem flag_exec (m : Mem) (x y z : Bool)
    (a : m 15=[.bit x] := by rfl) (b : m 20=[.bit y] := by rfl) (c : m 23=[.bit z] := by rfl)
    (e : m 6=[] := by rfl) :
    flag.Exec m (put m 6 (mark (x && (y && z)))) 1 := by
  have h : Runs flagRule false m true (put m 6 (mark (x && (y && z)))) 1 := by
    apply Runs.one rfl
    intro i; by_cases hi : i=6
    · subst i
      simp only [flagRule,peek,a,b,c,put,ite_true,e]
      cases x <;> cases y <;> cases z <;> rfl
    · simp [flagRule,put,hi,Cmd.act]
  exact (Sweep.identity Slot).invoke (fun _ => rfl) h
    (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

def keep (i : Slot) : Bool := decide (i.val < 7 ∨ i.val = 8 ∨ i.val = 14)
def checkCore : Block Slot :=
  (((((((((((((((((lit 10 (term (-1))).seq
    (lit 9 (term 4))).seq
    (lit 8 (term 2))).seq
    (Lift.init 1 11)).seq
    (Lift.mul 1 1 12)).seq
    (Lift.minus 2 12 13)).seq
    (call (Lift.mapCoeff Div.block) 9 13 14)).seq
    (call (Lift.All.block Divisible.block) 9 13 15)).seq
    (Lift.mul 3 3 16)).seq
    (Lift.mul 1 3 17)).seq
    (Lift.minus 14 16 18)).seq
    (Lift.minus 18 17 19)).seq
    (call (Lift.All.block Divisible.block) 8 19 20)).seq
    (Lift.mul 1 4 21)).seq
    (Lift.minus 11 21 22)).seq
    (call (Lift.All.block Divisible.block) 8 22 23)).seq
    (flag))

def check := checkCore.seq (Sweep.program keep)

theorem check_exec (A : ℕ) (l target : Word) (t : ℕ) (w y b : Word)
    (pos : 0<l.length) (ht : target.length=l.length) (hw : w.length=l.length)
    (hy : y.length=l.length) (hb : b.length=l.length) :
    check.Exec (mem l target t w y b)
      (checked (mem l target t w y b) (deltaQuot A l target w) (checkRun A l target w y b).1)
      (200*(checkRun A l target w y b).2) := by
  let m0 := mem l target t w y b
  let initialOne := initial l.length 1
  have hi : initialOne.length = l.length := initial_length _ _
  have r1 := literal 10 m0 (term (-1))
  let m1 := put m0 10 (term (-1))
  have r2 := literal 9 m1 (term 4)
  let m2 := put m1 9 (term 4)
  have r3 := literal 8 m2 (term 2)
  let m3 := put m2 8 (term 2)
  have r4 := init_exec 1 l pos 11 m3
  let m4 := put m3 11 (word initialOne)
  let ww := multiplyRun A l w w
  have hww : ww.1.length=l.length := by unfold ww; rw [multiply_value];exact multiply_length _ _ _ pos
  have r5 := mul_exec A l w w pos hw hw 1 1 12 m4
  let m5 := put m4 12 (word ww.1)
  let delta := subRun A target ww.1
  have hd : delta.1.length=l.length := by unfold delta; simp only [sub_value,sub,scale,List.length_map,add_length,ht,hww,max_self]
  have r6 := minus_exec A target ww.1 (ht.trans hww.symm) 2 12 13 m5
  let m6 := put m5 13 (word delta.1)
  let c := quotientRun A 4 delta.1
  have hc : c.1.length=l.length := by unfold c; rw [quotient_value]; simp only [coefficientDiv,List.length_map,hd]
  have r7 := store (Lift.quotient_exec Lift.quotient A 4 (by decide) delta.1) 9 13 14 m6
  let m7 := put m6 14 (word c.1)
  let test4 := dividesRun A 4 delta.1
  have r8 := store (Lift.All.exec Lift.divides A 4 (by decide) delta.1) 9 13 15 m7
  let m8 := put m7 15 [.bit test4.1]
  let yy := multiplyRun A l y y
  have hyy : yy.1.length=l.length := by unfold yy; rw [multiply_value];exact multiply_length _ _ _ pos
  have r9 := mul_exec A l y y pos hy hy 3 3 16 m8
  let m9 := put m8 16 (word yy.1)
  let wy := multiplyRun A l w y
  have hwy : wy.1.length=l.length := by unfold wy; rw [multiply_value];exact multiply_length _ _ _ pos
  have r10 := mul_exec A l w y pos hw hy 1 3 17 m9
  let m10 := put m9 17 (word wy.1)
  let diff := subRun A c.1 yy.1
  have hdiff : diff.1.length=l.length := by unfold diff; simp only [sub_value,sub,scale,List.length_map,add_length,hc,hyy,max_self]
  have r11 := minus_exec A c.1 yy.1 (hc.trans hyy.symm) 14 16 18 m10
  let m11 := put m10 18 (word diff.1)
  let f := subRun A diff.1 wy.1
  have r12 := minus_exec A diff.1 wy.1 (hdiff.trans hwy.symm) 18 17 19 m11
  let m12 := put m11 19 (word f.1)
  let testY := dividesRun A 2 f.1
  have r13 := store (Lift.All.exec Lift.divides A 2 (by decide) f.1) 8 19 20 m12
  let m13 := put m12 20 [.bit testY.1]
  let wb := multiplyRun A l w b
  have hwb : wb.1.length=l.length := by unfold wb; rw [multiply_value];exact multiply_length _ _ _ pos
  have r14 := mul_exec A l w b pos hw hb 1 4 21 m13
  let m14 := put m13 21 (word wb.1)
  let g := subRun A initialOne wb.1
  have r15 := minus_exec A initialOne wb.1 (hi.trans hwb.symm) 11 21 22 m14
  let m15 := put m14 22 (word g.1)
  let testB := dividesRun A 2 g.1
  have r16 := store (Lift.All.exec Lift.divides A 2 (by decide) g.1) 8 22 23 m15
  let m16 := put m15 23 [.bit testB.1]
  have r17 := flag_exec m16 test4.1 testY.1 testB.1
  let m17 := put m16 6 (mark (test4.1 && (testY.1 && testB.1)))
  have all := ((((((((((((((((r1.seq r2).seq r3).seq r4).seq r5).seq r6).seq r7).seq r8).seq r9).seq r10).seq r11).seq r12).seq r13).seq r14).seq r15).seq r16).seq r17)
  have fin : Sweep.retain keep m17 = checked m0 c.1 (test4.1 && (testY.1 && testB.1)) := by
    funext i; fin_cases i <;> rfl
  have blank : ∀ i, keep i=false → (m0 i).length ≤ 0 := by
    intro i h; fin_cases i <;> first | exact absurd h (by decide) | exact le_rfl
  have pw : w≠[] := by intro e; simp [e] at hw; omega
  have le : (word w).length+(word w).length+(word l).length+2 ≤ 2*ww.2 :=
    Stream.multiply_lengths A l w w pos pw pw
  have overhead : 16*(l.length+1) ≤ 16*(A+1)*(l.length+1) := Nat.mul_le_mul_right _ (by omega)
  apply (all.sweep keep blank fin).mono
  change 2*((2*(term (-1)).length+1)+1+(2*(term 4).length+1)+1+(2*(term 2).length+1)+1+(2*(word l).length+l.length+2*width 1+10)+1+(36*ww.2+5)+1+(7*delta.2+18)+1+((3*4+1)*c.2+5)+1+((4+1)*test4.2+7)+1+(36*yy.2+5)+1+(36*wy.2+5)+1+(7*diff.2+18)+1+(7*f.2+18)+1+((4+1)*testY.2+7)+1+(36*wb.2+5)+1+(7*g.2+18)+1+((4+1)*testB.2+7)+1+(1))+0+2 ≤ 200*(ww.2+delta.2+c.2+test4.2+yy.2+wy.2+diff.2+f.2+testY.2+wb.2+g.2+testB.2+16*(A+1)*(l.length+1))
  have p₁ : (term (-1)).length=2 := rfl
  have p₂ : (term 4).length=4 := rfl
  have p₃ : (term 2).length=3 := rfl
  have p₄ : width 1=2 := rfl
  omega

end BitTape.Order.Seed
#print axioms BitTape.Order.Seed.check_exec
