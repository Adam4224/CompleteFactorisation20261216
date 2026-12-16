module

public import BitTapeOrderInstr
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Complete ordered lift over a single bank. Every occurrence of order
multiplication and signed arithmetic has its own tape receipt. Only
the one-coefficient positive-modulus centering operation is abstract. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

def fixed (l w c : Word) (t : L) : Mem :=
  put (put (put (put (put (put (put (fun _ => []) 0 (word l)) 1 (word w)) 2 (word c))
    9 (term 2)) 10 (term (-1))) 11 (word (initial l.length 2))) 29 t

def before (l w c : Word) (s : BitPublicLiftClock.State) (t : L) : Mem :=
  put (put (put (fixed l w c t) 3 (term s.1)) 4 (word s.2.1)) 5 (word s.2.2)

def after (l w c : Word) (s : BitPublicLiftClock.State) (t : L) : Mem :=
  put (put (put (fixed l w c t) 6 (term s.1)) 7 (word s.2.1)) 8 (word s.2.2)

def keep (i : Slot) : Bool := decide ((i.val < 3) ∨ (6 ≤ i.val ∧ i.val ≤ 11) ∨ i.val = 29)

def raw (P : Block Port) : Block Slot :=
  ((((((((((((((mul 4 4 12).seq
    (mul 1 4 13)).seq
    (minus 2 12 14)).seq
    (minus 14 13 15)).seq
    (mul 15 5 16)).seq
    (plus 4 16 17)).seq
    (call Stream.scale 9 17 18)).seq
    (plus 18 1 19)).seq
    (mul 19 5 20)).seq
    (minus 11 20 21)).seq
    (mul 5 21 22)).seq
    (square 3 6)).seq
    (call (mapCoeff P) 6 17 7)).seq
    (call (mapCoeff P) 6 22 8))
def step (P : Block Port) := (raw P).seq (Sweep.program keep)

theorem spill (l w c : Word) (t : L) (q : ℤ) (y b : Word) (i : Slot) (e : keep i=false) :
    (before l w c (q,y,b) t i).length ≤ width q+(word y).length+(word b).length := by
  have u : (term q).length=width q := Add.term_length _
  fin_cases i <;> first | exact absurd e (by decide) | exact Nat.zero_le _ | (change (term q).length ≤ _; omega) | (change (word y).length ≤ _; omega) | (change (word b).length ≤ _; omega)

theorem run {P : Block Port} {C : ℕ} (H : Center P C)
    (A : ℕ) (l w c : Word) (pos : 0<l.length) (hw : w.length=l.length)
    (hc : c.length=l.length) (s : BitPublicLiftClock.State) (hq : 0<s.1) (hy : s.2.1.length=l.length)
    (hb : s.2.2.length=l.length) (t : L) :
    (step P).Exec (before l w c s t) (after l w c (liftRun A l w c s).1 t)
      ((6*C+100)*(liftRun A l w c s).2+500) := by
  rcases s with ⟨q,y,b⟩
  change 0<q at hq
  change y.length=l.length at hy
  change b.length=l.length at hb
  let m0 := before l w c (q,y,b) t
  let init := initial l.length 2
  have hi : init.length=l.length := initial_length _ _
  let yy := multiplyRun A l y y
  have hyy : yy.1.length=l.length := by unfold yy; rw [multiply_value]; exact multiply_length _ _ _ pos
  have s1 := mul_exec A l y y pos hy hy 4 4 12 m0
  let m1 := put m0 12 (word yy.1)
  let wy := multiplyRun A l w y
  have hwy : wy.1.length=l.length := by unfold wy; rw [multiply_value]; exact multiply_length _ _ _ pos
  have s2 := mul_exec A l w y pos hw hy 1 4 13 m1
  let m2 := put m1 13 (word wy.1)
  let first := subRun A c yy.1
  have hfirst : first.1.length=l.length := by unfold first; simp only [sub_value,sub,add_length,scale,List.length_map,hc,hyy,max_self]
  have s3 := minus_exec A c yy.1 (hc.trans hyy.symm) 2 12 14 m2
  let m3 := put m2 14 (word first.1)
  let defect := subRun A first.1 wy.1
  have hdefect : defect.1.length=l.length := by unfold defect; simp only [sub_value,sub,add_length,scale,List.length_map,hfirst,hwy,max_self]
  have s4 := minus_exec A first.1 wy.1 (hfirst.trans hwy.symm) 14 13 15 m3
  let m4 := put m3 15 (word defect.1)
  let correction := multiplyRun A l defect.1 b
  have hcorrection : correction.1.length=l.length := by unfold correction; rw [multiply_value]; exact multiply_length _ _ _ pos
  have s5 := mul_exec A l defect.1 b pos hdefect hb 15 5 16 m4
  let m5 := put m4 16 (word correction.1)
  let u := addRun A y correction.1
  have hu : u.1.length=l.length := by unfold u; simp only [add_value,add_length,hy,hcorrection,max_self]
  have s6 := plus_exec A y correction.1 (hy.trans hcorrection.symm) 4 16 17 m5
  let m6 := put m5 17 (word u.1)
  let doubled := scaleRun A 2 u.1
  have hdoubled : doubled.1.length=l.length := by unfold doubled; rw [scale_value]; simp only [scale,List.length_map,hu]
  have s7 := store (Stream.scale_exec A 2 u.1) 9 17 18 m6
  let m7 := put m6 18 (word doubled.1)
  let derivative := addRun A doubled.1 w
  have hderivative : derivative.1.length=l.length := by unfold derivative; simp only [add_value,add_length,hdoubled,hw,max_self]
  have s8 := plus_exec A doubled.1 w (hdoubled.trans hw.symm) 18 1 19 m7
  let m8 := put m7 19 (word derivative.1)
  let db := multiplyRun A l derivative.1 b
  have hdb : db.1.length=l.length := by unfold db; rw [multiply_value]; exact multiply_length _ _ _ pos
  have s9 := mul_exec A l derivative.1 b pos hderivative hb 19 5 20 m8
  let m9 := put m8 20 (word db.1)
  let err := subRun A init db.1
  have herr : err.1.length=l.length := by unfold err; simp only [sub_value,sub,add_length,scale,List.length_map,hi,hdb,max_self]
  have s10 := minus_exec A init db.1 (hi.trans hdb.symm) 11 20 21 m9
  let m10 := put m9 21 (word err.1)
  let v := multiplyRun A l b err.1
  have s11 := mul_exec A l b err.1 pos hb herr 5 21 22 m10
  let m11 := put m10 22 (word v.1)
  let next := signedProduct q q
  have hn : 0<next := by unfold next; rw [signed_value];exact mul_pos hq hq
  have s12 := square_exec A q 3 6 m11
  let m12 := put m11 6 (term next)
  let root := centerRun A next u.1
  have s13 := store (center_exec H A next hn u.1) 6 17 7 m12
  let m13 := put m12 7 (word root.1)
  let inv := centerRun A next v.1
  have s14 := store (center_exec H A next hn v.1) 6 22 8 m13
  let m14 := put m13 8 (word inv.1)
  have all := (((((((((((((s1.seq s2).seq s3).seq s4).seq s5).seq s6).seq s7).seq s8).seq s9).seq s10).seq s11).seq s12).seq s13).seq s14)
  have fin : Sweep.retain keep m14 = after l w c (next,root.1,inv.1) t := by
    funext i; fin_cases i <;> rfl
  have total := all.sweep keep (spill l w c t q y b) fin
  have py : y≠[] := by intro e; simp [e] at hy; omega
  have pb : b≠[] := by intro e; simp [e] at hb; omega
  have pe : err.1≠[] := by intro e; simp [e] at herr; omega
  have ly : (word y).length+(word y).length+(word l).length+2 ≤ 2*yy.2 :=
    Stream.multiply_lengths A l y y pos py py
  have lb : (word b).length+(word err.1).length+(word l).length+2 ≤ 2*v.2 :=
    Stream.multiply_lengths A l b err.1 pos pb pe
  have lq := Stream.mul_base A q q
  apply total.mono
  change 2*((36*yy.2+5)+1+(36*wy.2+5)+1+(7*first.2+18)+1+(7*defect.2+18)+1+(36*correction.2+5)+1+(7*u.2+17)+1+(2*doubled.2+5)+1+(7*derivative.2+17)+1+(36*db.2+5)+1+(7*err.2+18)+1+(36*v.2+5)+1+(mulTicks A q q+8)+1+((3*C+1)*root.2+5)+1+((3*C+1)*inv.2+5))+(width q+(word y).length+(word b).length)+2 ≤ (6*C+100)*(yy.2+wy.2+first.2+defect.2+correction.2+u.2+doubled.2+derivative.2+db.2+err.2+v.2+mulTicks A q q+root.2+inv.2+16*(A+1)*(l.length+1))+500
  simp only [Nat.mul_add (6*C+100)]
  simp only [Nat.add_mul (6*C),Nat.add_mul (3*C),mul_assoc 3 C,
    mul_assoc 6 C,one_mul]
  omega

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.run
