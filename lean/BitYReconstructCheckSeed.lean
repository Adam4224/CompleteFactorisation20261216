module

public import BitYReconstructIterate
public import BitYReconstructTests
public import BitYReconstructSubtract

@[expose] public section

/-! The charged tests for a candidate Hensel seed. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run addRun scaleRun multiplyRun)
open BitPublicLiftClock (checkRun subRun quotientRun dividesRun)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

def andBit (P Q : T) : T := .branch P (truth false) Q

theorem and_bit {P Q ρ : T} {p q : Bool} {i j : ℕ} (h : Within P ρ (.bit p) i)
    (k : Within Q ρ (.bit q) j) : Within (andBit P Q) ρ (.bit (p && q)) (i+j+2) := by
  cases p with
  | false => exact (Within.no h Within.literal).mono (by omega)
  | true => exact (Within.yes h k).mono (by omega)

def checkRunOps : List T :=
  [multiplyCode (.fst (register 0)) (.fst (.snd (register 0))) (.fst (.snd (.snd (.snd (register 0))))) (.fst (.snd (.snd (.snd (register 0))))),
   subCode (.fst (register 1)) (.fst (.snd (.snd (register 1)))) (.fst (register 0)),
   quotientCode (.fst (register 2)) (signed (4)) (.fst (register 0)),
   dividesCode (.fst (register 3)) (signed (4)) (.fst (register 1)),
   multiplyCode (.fst (register 4)) (.fst (.snd (register 4))) (.fst (.snd (.snd (.snd (.snd (register 4)))))) (.fst (.snd (.snd (.snd (.snd (register 4)))))),
   multiplyCode (.fst (register 5)) (.fst (.snd (register 5))) (.fst (.snd (.snd (.snd (register 5))))) (.fst (.snd (.snd (.snd (.snd (register 5)))))),
   subCode (.fst (register 6)) (.fst (register 3)) (.fst (register 1)),
   subCode (.fst (register 7)) (.fst (register 0)) (.fst (register 1)),
   dividesCode (.fst (register 8)) (signed (2)) (.fst (register 0)),
   multiplyCode (.fst (register 9)) (.fst (.snd (register 9))) (.fst (.snd (.snd (.snd (register 9))))) (.snd (.snd (.snd (.snd (.snd (register 9)))))),
   initialDebit (.fst (register 10)) (.fst (.snd (register 10))) 1,
   subCode (.fst (register 11)) (.fst (register 0)) (.fst (register 1)),
   dividesCode (.fst (register 12)) (signed (2)) (.fst (register 0))]

def checkRunFinish : T :=
  .mk (andBit (.fst (register 9)) (andBit (.fst (register 4)) (.fst (register 0)))) (sumCode [(.snd (register 12)), (.snd (register 11)), (.snd (register 10)), (.snd (register 9)), (.snd (register 8)), (.snd (register 7)), (.snd (register 6)), (.snd (register 5)), (.snd (register 4)), (.snd (register 3)), (.snd (register 1)), (.snd (register 0)), (.snd (register 2))])

def checkRunLoop : T := sequence checkRunOps checkRunFinish

def checkRunCode (A LOW TARGET W Y B : T) : T :=
  .app (.lam checkRunLoop) (.mk A (.mk LOW (.mk TARGET (.mk W (.mk Y B)))))

def checkRunCore (B : ℕ) := iterateWork B+100
def checkRunWork (B : ℕ) := checkRunCore B+2000*B+10000

theorem checkRun_body (A B : ℕ) (low target w y b : Word) (ρ : T)
    (fit : (checkRun A low target w y b).2.size≤B) :
    Within checkRunLoop (push (.pair (num A) (.pair (wordTree low) (.pair (wordTree target) (.pair (wordTree w) (.pair (wordTree y) (wordTree b)))))) checkRunLoop ρ)
      (runTree T.bit (checkRun A low target w y b)) (checkRunWork B*(checkRun A low target w y b).2) := by
  let ww := multiplyRun A low w w
  let delta := subRun A target ww.1
  let c := quotientRun A 4 delta.1
  let test4 := dividesRun A 4 delta.1
  let yy := multiplyRun A low y y
  let wy := multiplyRun A low w y
  let diff := subRun A c.1 yy.1
  let f := subRun A diff.1 wy.1
  let testY := dividesRun A 2 f.1
  let wb := multiplyRun A low w b
  let one := (initial low.length 1,dimensionFee A low.length)
  let g := subRun A one.1 wb.1
  let testB := dividesRun A 2 g.1
  let e0 := push (.pair (num A) (.pair (wordTree low) (.pair (wordTree target) (.pair (wordTree w) (.pair (wordTree y) (wordTree b)))))) checkRunLoop ρ
  let F := checkRunCore B
  let total := ww.2+delta.2+c.2+test4.2+yy.2+wy.2+diff.2+f.2+testY.2+wb.2+g.2+testB.2+one.2
  have bound : total.size≤B := fit
  have size {f : ℕ} (h : f≤total) : f.size≤B := (Nat.size_le_size h).trans bound
  dsimp only [total] at size
  have a0A : Within (.fst (register 0)) e0 (num A) 3 := (Ancestor.reg .here).left
  have a0low : Within (.fst (.snd (register 0))) e0 (wordTree low) 4 := (Ancestor.reg .here).right.left
  have a0w : Within (.fst (.snd (.snd (.snd (register 0))))) e0 (wordTree w) 6 := (Ancestor.reg .here).right.right.right.left
  have w0 := multiply_counted a0A a0low a0w a0w (size (f:=ww.2) (by omega))
  have rec0 : Within (multiplyCode (.fst (register 0)) (.fst (.snd (register 0))) (.fst (.snd (.snd (.snd (register 0))))) (.fst (.snd (.snd (.snd (register 0)))))) e0 (runTree wordTree ww) (F*ww.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork multiplyWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right ww.2 m
    exact w0.mono (by
      change 3+4+6+6+multiplyWork B*ww.2+5 ≤ F*ww.2+350
      omega)
  let e1 := push (runTree wordTree ww) (sequence (checkRunOps.drop 1) checkRunFinish) e0
  have a1A : Within (.fst (register 1)) e1 (num A) 5 := (Ancestor.reg (.above .here)).left
  have a1target : Within (.fst (.snd (.snd (register 1)))) e1 (wordTree target) 7 := (Ancestor.reg (.above .here)).right.right.left
  have a1ww : Within (.fst (register 0)) e1 (wordTree ww.1) 3 := (Ancestor.reg .here).left
  have w1 := sub_counted a1A a1target a1ww (size (f:=delta.2) (by omega))
  have rec1 : Within (subCode (.fst (register 1)) (.fst (.snd (.snd (register 1)))) (.fst (register 0))) e1 (runTree wordTree delta) (F*delta.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right delta.2 m
    exact w1.mono (by
      change 5+7+3+(2*wordWork B)*delta.2+5 ≤ F*delta.2+350
      omega)
  let e2 := push (runTree wordTree delta) (sequence (checkRunOps.drop 2) checkRunFinish) e1
  have a2A : Within (.fst (register 2)) e2 (num A) 7 := (Ancestor.reg (.above (.above .here))).left
  have a2delta : Within (.fst (register 0)) e2 (wordTree delta.1) 3 := (Ancestor.reg .here).left
  have w2 := quotient_counted a2A (Within.literal (y:=integer (4))) a2delta (size (f:=c.2) (by omega))
  have rec2 : Within (quotientCode (.fst (register 2)) (signed (4)) (.fst (register 0))) e2 (runTree wordTree c) (F*c.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork divideWordWork divideItemWork loopOver
      omega
    have p := Nat.mul_le_mul_right c.2 m
    exact w2.mono (by
      change 7+7+1+3+divideWordWork B*c.2 ≤ F*c.2+350
      omega)
  let e3 := push (runTree wordTree c) (sequence (checkRunOps.drop 3) checkRunFinish) e2
  have a3A : Within (.fst (register 3)) e3 (num A) 9 := (Ancestor.reg (.above (.above (.above .here)))).left
  have a3delta : Within (.fst (register 1)) e3 (wordTree delta.1) 5 := (Ancestor.reg (.above .here)).left
  have w3 := divides_counted a3A (Within.literal (y:=integer (4))) a3delta (size (f:=test4.2) (by omega))
  have rec3 : Within (dividesCode (.fst (register 3)) (signed (4)) (.fst (register 1))) e3 (runTree T.bit test4) (F*test4.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork divideWordWork divideItemWork loopOver
      omega
    have p := Nat.mul_le_mul_right test4.2 m
    exact w3.mono (by
      change 9+1+5+divideWordWork B*test4.2+4 ≤ F*test4.2+350
      omega)
  let e4 := push (runTree T.bit test4) (sequence (checkRunOps.drop 4) checkRunFinish) e3
  have a4A : Within (.fst (register 4)) e4 (num A) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).left
  have a4low : Within (.fst (.snd (register 4))) e4 (wordTree low) 12 := (Ancestor.reg (.above (.above (.above (.above .here))))).right.left
  have a4y : Within (.fst (.snd (.snd (.snd (.snd (register 4)))))) e4 (wordTree y) 15 := (Ancestor.reg (.above (.above (.above (.above .here))))).right.right.right.right.left
  have w4 := multiply_counted a4A a4low a4y a4y (size (f:=yy.2) (by omega))
  have rec4 : Within (multiplyCode (.fst (register 4)) (.fst (.snd (register 4))) (.fst (.snd (.snd (.snd (.snd (register 4)))))) (.fst (.snd (.snd (.snd (.snd (register 4))))))) e4 (runTree wordTree yy) (F*yy.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork multiplyWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right yy.2 m
    exact w4.mono (by
      change 11+12+15+15+multiplyWork B*yy.2+5 ≤ F*yy.2+350
      omega)
  let e5 := push (runTree wordTree yy) (sequence (checkRunOps.drop 5) checkRunFinish) e4
  have a5A : Within (.fst (register 5)) e5 (num A) 13 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).left
  have a5low : Within (.fst (.snd (register 5))) e5 (wordTree low) 14 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).right.left
  have a5w : Within (.fst (.snd (.snd (.snd (register 5))))) e5 (wordTree w) 16 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).right.right.right.left
  have a5y : Within (.fst (.snd (.snd (.snd (.snd (register 5)))))) e5 (wordTree y) 17 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).right.right.right.right.left
  have w5 := multiply_counted a5A a5low a5w a5y (size (f:=wy.2) (by omega))
  have rec5 : Within (multiplyCode (.fst (register 5)) (.fst (.snd (register 5))) (.fst (.snd (.snd (.snd (register 5))))) (.fst (.snd (.snd (.snd (.snd (register 5))))))) e5 (runTree wordTree wy) (F*wy.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork multiplyWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right wy.2 m
    exact w5.mono (by
      change 13+14+16+17+multiplyWork B*wy.2+5 ≤ F*wy.2+350
      omega)
  let e6 := push (runTree wordTree wy) (sequence (checkRunOps.drop 6) checkRunFinish) e5
  have a6A : Within (.fst (register 6)) e6 (num A) 15 := (Ancestor.reg (.above (.above (.above (.above (.above (.above .here))))))).left
  have a6c : Within (.fst (register 3)) e6 (wordTree c.1) 9 := (Ancestor.reg (.above (.above (.above .here)))).left
  have a6yy : Within (.fst (register 1)) e6 (wordTree yy.1) 5 := (Ancestor.reg (.above .here)).left
  have w6 := sub_counted a6A a6c a6yy (size (f:=diff.2) (by omega))
  have rec6 : Within (subCode (.fst (register 6)) (.fst (register 3)) (.fst (register 1))) e6 (runTree wordTree diff) (F*diff.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right diff.2 m
    exact w6.mono (by
      change 15+9+5+(2*wordWork B)*diff.2+5 ≤ F*diff.2+350
      omega)
  let e7 := push (runTree wordTree diff) (sequence (checkRunOps.drop 7) checkRunFinish) e6
  have a7A : Within (.fst (register 7)) e7 (num A) 17 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above .here)))))))).left
  have a7diff : Within (.fst (register 0)) e7 (wordTree diff.1) 3 := (Ancestor.reg .here).left
  have a7wy : Within (.fst (register 1)) e7 (wordTree wy.1) 5 := (Ancestor.reg (.above .here)).left
  have w7 := sub_counted a7A a7diff a7wy (size (f:=f.2) (by omega))
  have rec7 : Within (subCode (.fst (register 7)) (.fst (register 0)) (.fst (register 1))) e7 (runTree wordTree f) (F*f.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right f.2 m
    exact w7.mono (by
      change 17+3+5+(2*wordWork B)*f.2+5 ≤ F*f.2+350
      omega)
  let e8 := push (runTree wordTree f) (sequence (checkRunOps.drop 8) checkRunFinish) e7
  have a8A : Within (.fst (register 8)) e8 (num A) 19 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))).left
  have a8f : Within (.fst (register 0)) e8 (wordTree f.1) 3 := (Ancestor.reg .here).left
  have w8 := divides_counted a8A (Within.literal (y:=integer (2))) a8f (size (f:=testY.2) (by omega))
  have rec8 : Within (dividesCode (.fst (register 8)) (signed (2)) (.fst (register 0))) e8 (runTree T.bit testY) (F*testY.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork divideWordWork divideItemWork loopOver
      omega
    have p := Nat.mul_le_mul_right testY.2 m
    exact w8.mono (by
      change 19+1+3+divideWordWork B*testY.2+4 ≤ F*testY.2+350
      omega)
  let e9 := push (runTree T.bit testY) (sequence (checkRunOps.drop 9) checkRunFinish) e8
  have a9A : Within (.fst (register 9)) e9 (num A) 21 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).left
  have a9low : Within (.fst (.snd (register 9))) e9 (wordTree low) 22 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).right.left
  have a9w : Within (.fst (.snd (.snd (.snd (register 9))))) e9 (wordTree w) 24 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).right.right.right.left
  have a9b : Within (.snd (.snd (.snd (.snd (.snd (register 9)))))) e9 (wordTree b) 25 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).right.right.right.right.right
  have w9 := multiply_counted a9A a9low a9w a9b (size (f:=wb.2) (by omega))
  have rec9 : Within (multiplyCode (.fst (register 9)) (.fst (.snd (register 9))) (.fst (.snd (.snd (.snd (register 9))))) (.snd (.snd (.snd (.snd (.snd (register 9))))))) e9 (runTree wordTree wb) (F*wb.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork multiplyWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right wb.2 m
    exact w9.mono (by
      change 21+22+24+25+multiplyWork B*wb.2+5 ≤ F*wb.2+350
      omega)
  let e10 := push (runTree wordTree wb) (sequence (checkRunOps.drop 10) checkRunFinish) e9
  have a10A : Within (.fst (register 10)) e10 (num A) 23 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))).left
  have a10low : Within (.fst (.snd (register 10))) e10 (wordTree low) 24 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))).right.left
  have w10 := initial_debit_counted 1 a10A a10low (size (f:=one.2) (by omega))
  have rec10 : Within (initialDebit (.fst (register 10)) (.fst (.snd (register 10))) 1) e10 (runTree wordTree one) (F*one.2+350) := by
    have m : feeBook B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork
      omega
    have p := Nat.mul_le_mul_right one.2 m
    exact w10.mono (by
      change 23+24+feeBook B*one.2 ≤ F*one.2+350
      omega)
  let e11 := push (runTree wordTree one) (sequence (checkRunOps.drop 11) checkRunFinish) e10
  have a11A : Within (.fst (register 11)) e11 (num A) 25 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))).left
  have a11one : Within (.fst (register 0)) e11 (wordTree one.1) 3 := (Ancestor.reg .here).left
  have a11wb : Within (.fst (register 1)) e11 (wordTree wb.1) 5 := (Ancestor.reg (.above .here)).left
  have w11 := sub_counted a11A a11one a11wb (size (f:=g.2) (by omega))
  have rec11 : Within (subCode (.fst (register 11)) (.fst (register 0)) (.fst (register 1))) e11 (runTree wordTree g) (F*g.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right g.2 m
    exact w11.mono (by
      change 25+3+5+(2*wordWork B)*g.2+5 ≤ F*g.2+350
      omega)
  let e12 := push (runTree wordTree g) (sequence (checkRunOps.drop 12) checkRunFinish) e11
  have a12A : Within (.fst (register 12)) e12 (num A) 27 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))))).left
  have a12g : Within (.fst (register 0)) e12 (wordTree g.1) 3 := (Ancestor.reg .here).left
  have w12 := divides_counted a12A (Within.literal (y:=integer (2))) a12g (size (f:=testB.2) (by omega))
  have rec12 : Within (dividesCode (.fst (register 12)) (signed (2)) (.fst (register 0))) e12 (runTree T.bit testB) (F*testB.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F checkRunCore iterateWork liftBilling liftWork divideWordWork divideItemWork loopOver
      omega
    have p := Nat.mul_le_mul_right testB.2 m
    exact w12.mono (by
      change 27+1+3+divideWordWork B*testB.2+4 ≤ F*testB.2+350
      omega)
  let e13 := push (runTree T.bit testB) (sequence (checkRunOps.drop 13) checkRunFinish) e12
  have test4Read : Within (.fst (register 9)) e13 (T.bit test4.1) 21 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).left
  have testYRead : Within (.fst (register 4)) e13 (T.bit testY.1) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).left
  have testBRead : Within (.fst (register 0)) e13 (T.bit testB.1) 3 := (Ancestor.reg .here).left
  have answer := and_bit test4Read (and_bit testYRead testBRead)
  have fee_ww : Within (.snd (register 12)) e13 (num ww.2) 27 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))))).right
  have fee_delta : Within (.snd (register 11)) e13 (num delta.2) 25 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))).right
  have fee_c : Within (.snd (register 10)) e13 (num c.2) 23 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))).right
  have fee_test4 : Within (.snd (register 9)) e13 (num test4.2) 21 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).right
  have fee_yy : Within (.snd (register 8)) e13 (num yy.2) 19 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))).right
  have fee_wy : Within (.snd (register 7)) e13 (num wy.2) 17 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above .here)))))))).right
  have fee_diff : Within (.snd (register 6)) e13 (num diff.2) 15 := (Ancestor.reg (.above (.above (.above (.above (.above (.above .here))))))).right
  have fee_f : Within (.snd (register 5)) e13 (num f.2) 13 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).right
  have fee_testY : Within (.snd (register 4)) e13 (num testY.2) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).right
  have fee_wb : Within (.snd (register 3)) e13 (num wb.2) 9 := (Ancestor.reg (.above (.above (.above .here)))).right
  have fee_g : Within (.snd (register 1)) e13 (num g.2) 5 := (Ancestor.reg (.above .here)).right
  have fee_testB : Within (.snd (register 0)) e13 (num testB.2) 3 := (Ancestor.reg .here).right
  have fee_one : Within (.snd (register 2)) e13 (num one.2) 7 := (Ancestor.reg (.above (.above .here))).right
  have fees : Reads e13 [(.snd (register 12)), (.snd (register 11)), (.snd (register 10)), (.snd (register 9)), (.snd (register 8)), (.snd (register 7)), (.snd (register 6)), (.snd (register 5)), (.snd (register 4)), (.snd (register 3)), (.snd (register 1)), (.snd (register 0)), (.snd (register 2))] (ww.2+(delta.2+(c.2+(test4.2+(yy.2+(wy.2+(diff.2+(f.2+(testY.2+(wb.2+(g.2+(testB.2+(one.2+0))))))))))))) 196 :=
    .cons fee_ww (.cons fee_delta (.cons fee_c (.cons fee_test4 (.cons fee_yy (.cons fee_wy (.cons fee_diff (.cons fee_f (.cons fee_testY (.cons fee_wb (.cons fee_g (.cons fee_testB (.cons fee_one (.nil)))))))))))))
  have seq : MeteredBinds F checkRunOps checkRunFinish e0 e13 (ww.2+(delta.2+(c.2+(test4.2+(yy.2+(wy.2+(diff.2+(f.2+(testY.2+(wb.2+(one.2+(g.2+(testB.2+0))))))))))))) 4576 :=
    .cons rec0 (.cons rec1 (.cons rec2 (.cons rec3 (.cons rec4 (.cons rec5 (.cons rec6 (.cons rec7 (.cons rec8 (.cons rec9 (.cons rec10 (.cons rec11 (.cons rec12 (.nil)))))))))))))
  have matchCost : (ww.2+(delta.2+(c.2+(test4.2+(yy.2+(wy.2+(diff.2+(f.2+(testY.2+(wb.2+(one.2+(g.2+(testB.2+0))))))))))))) = total := by
    simp only [total,Nat.add_zero]
    try ac_rfl
  have matchBills : (ww.2+(delta.2+(c.2+(test4.2+(yy.2+(wy.2+(diff.2+(f.2+(testY.2+(wb.2+(g.2+(testB.2+(one.2+0))))))))))))) = total := by
    simp only [total,Nat.add_assoc,Nat.add_zero]
  have paid := fees.run (matchBills.symm ▸ bound)
  have full := seq.run (Within.mk answer paid)
  rw [matchCost,matchBills] at full
  have r : checkRun A low target w y b = ((test4.1 && (testY.1 && testB.1)),total) := rfl
  rw [r]
  have pos : 0<total := by
    have h := dimension_length A low.length
    change low.length+1≤one.2 at h
    dsimp only [total]
    omega
  have room := Nat.le_mul_of_pos_right (2000*B+10000) pos
  refine full.mono ?_
  change F*total+4576+(21+(11+3+2)+2+(196+13*(80*B+24))+1)≤checkRunWork B*total
  rw [checkRunWork,Nat.add_assoc (checkRunCore B) (2000*B) 10000]
  change _≤(F+(2000*B+10000))*total
  rw [Nat.add_mul]
  omega

theorem check_run_counted {M L P W Y C ρ : T} {A B i j k l m n : ℕ} {low target w y b : Word}
    (a : Within M ρ (num A) i) (low' : Within L ρ (wordTree low) j)
    (target' : Within P ρ (wordTree target) k) (w' : Within W ρ (wordTree w) l)
    (y' : Within Y ρ (wordTree y) m) (b' : Within C ρ (wordTree b) n)
    (fit : (checkRun A low target w y b).2.size≤B) :
    Within (checkRunCode M L P W Y C) ρ (runTree T.bit (checkRun A low target w y b))
      (i+j+k+l+m+n+checkRunWork B*(checkRun A low target w y b).2+7) := by
  exact (Within.app Within.lam (Within.mk a (Within.mk low' (Within.mk target' (Within.mk w' (Within.mk y' b')))))
    (checkRun_body A B low target w y b ρ fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.check_run_counted
