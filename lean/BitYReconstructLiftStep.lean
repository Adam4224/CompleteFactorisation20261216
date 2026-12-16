module

public import BitYReconstructMultiply
public import BitYReconstructSubtract
public import BitYReconstructQuotient
public import BitYReconstructLiftSupport
public import BitYReconstructSequenceMeter

@[expose] public section

/-! A charged Hensel lift. Each operand is retained in its own lexical
binding. The final sum returns the exact debit for the source iteration. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run addRun scaleRun multiplyRun signedProduct mulTicks)
open BitPublicLiftClock (State liftRun subRun centerRun)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def liftWork (B : ℕ) := 10*feeBook B+10000*(B+1)
def liftBilling (B : ℕ) := liftWork B+2000*B+10000

def liftOps : List T :=
  [multiplyCode (.fst (register 0)) (.fst (.snd (register 0))) (.fst (.snd (.snd (.snd (.snd (.snd (register 0))))))) (.fst (.snd (.snd (.snd (.snd (.snd (register 0))))))),
   multiplyCode (.fst (register 1)) (.fst (.snd (register 1))) (.fst (.snd (.snd (register 1)))) (.fst (.snd (.snd (.snd (.snd (.snd (register 1))))))),
   subCode (.fst (register 2)) (.fst (.snd (.snd (.snd (register 2))))) (.fst (register 1)),
   subCode (.fst (register 3)) (.fst (register 0)) (.fst (register 1)),
   multiplyCode (.fst (register 4)) (.fst (.snd (register 4))) (.fst (register 0)) (.snd (.snd (.snd (.snd (.snd (.snd (register 4))))))),
   addWord (.fst (register 5)) (.fst (.snd (.snd (.snd (.snd (.snd (register 5))))))) (.fst (register 0)),
   scaleCode (.fst (register 6)) (signed 2) (.fst (register 0)),
   addWord (.fst (register 7)) (.fst (register 0)) (.fst (.snd (.snd (register 7)))),
   multiplyCode (.fst (register 8)) (.fst (.snd (register 8))) (.fst (register 0)) (.snd (.snd (.snd (.snd (.snd (.snd (register 8))))))),
   initialDebit (.fst (register 9)) (.fst (.snd (register 9))) 2,
   subCode (.fst (register 10)) (.fst (register 0)) (.fst (register 1)),
   multiplyCode (.fst (register 11)) (.fst (.snd (register 11))) (.snd (.snd (.snd (.snd (.snd (.snd (register 11))))))) (.fst (register 0)),
   mulIntPaid (.fst (register 12)) (.fst (.snd (.snd (.snd (.snd (register 12)))))) (.fst (.snd (.snd (.snd (.snd (register 12)))))),
   centerCode (.fst (register 13)) (.fst (register 0)) (.fst (register 7)),
   centerCode (.fst (register 14)) (.fst (register 1)) (.fst (register 2))]

def liftFinish : T :=
  .mk (.mk (.fst (register 2)) (.mk (.fst (register 1)) (.fst (register 0))))
    (sumCode [(.snd (register 14)), (.snd (register 13)), (.snd (register 12)), (.snd (register 11)), (.snd (register 10)), (.snd (register 9)), (.snd (register 8)), (.snd (register 7)), (.snd (register 6)), (.snd (register 4)), (.snd (register 3)), (.snd (register 2)), (.snd (register 1)), (.snd (register 0)), (.snd (register 5))])

def liftLoop : T := sequence liftOps liftFinish

def liftCode (M L W C S : T) : T :=
  .app (.lam liftLoop) (.mk M (.mk L (.mk W (.mk C S))))

theorem lift_body (A B : ℕ) (low w c : Word) (q : ℤ) (y b : Word) (ρ : T)
    (fit : (liftRun A low w c (q,y,b)).2.size≤B) :
    Within liftLoop
      (push (.pair (num A) (.pair (wordTree low) (.pair (wordTree w) (.pair (wordTree c) (stateTree (q,y,b)))))) liftLoop ρ)
      (runTree stateTree (liftRun A low w c (q,y,b)))
      (liftBilling B*(liftRun A low w c (q,y,b)).2) := by
  let yy := multiplyRun A low y y
  let wy := multiplyRun A low w y
  let first := subRun A c yy.1
  let defect := subRun A first.1 wy.1
  let correction := multiplyRun A low defect.1 b
  let u := addRun A y correction.1
  let doubled := scaleRun A 2 u.1
  let derivative := addRun A doubled.1 w
  let db := multiplyRun A low derivative.1 b
  let two := (initial low.length 2, dimensionFee A low.length)
  let err := subRun A two.1 db.1
  let v := multiplyRun A low b err.1
  let next := (signedProduct q q,mulTicks A q q)
  let root := centerRun A next.1 u.1
  let inverse := centerRun A next.1 v.1
  let pt : T := .pair (num A) (.pair (wordTree low) (.pair (wordTree w) (.pair (wordTree c) (stateTree (q,y,b)))))
  let e0 := push pt liftLoop ρ
  let F := liftWork B
  let total := yy.2+wy.2+first.2+defect.2+correction.2+u.2+doubled.2+derivative.2+db.2+err.2+v.2+next.2+root.2+inverse.2+two.2
  have fit' : total.size≤B := fit
  have size {v : ℕ} (h : v≤total) : v.size≤B := (Nat.size_le_size h).trans fit'
  dsimp only [total] at size
  have e0A : Within (.fst (register 0)) e0 (num A) 3 := (Ancestor.reg .here).left
  have e0low : Within (.fst (.snd (register 0))) e0 (wordTree low) 4 := (Ancestor.reg .here).right.left
  have e0y : Within (.fst (.snd (.snd (.snd (.snd (.snd (register 0))))))) e0 (wordTree y) 8 := (Ancestor.reg .here).right.right.right.right.right.left
  have w0 := multiply_counted e0A e0low e0y e0y (size (v:=yy.2) (by omega))
  have h0 : Within (multiplyCode (.fst (register 0)) (.fst (.snd (register 0))) (.fst (.snd (.snd (.snd (.snd (.snd (register 0))))))) (.fst (.snd (.snd (.snd (.snd (.snd (register 0)))))))) e0 (runTree wordTree yy) (F*yy.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F liftWork multiplyWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right yy.2 m
    exact w0.mono (by
      change 3+4+8+8+multiplyWork B*yy.2+5 ≤ F*yy.2+350
      omega)
  let e1 := push (runTree wordTree yy) (sequence (liftOps.drop 1) liftFinish) e0
  have e1A : Within (.fst (register 1)) e1 (num A) 5 := (Ancestor.reg (.above .here)).left
  have e1low : Within (.fst (.snd (register 1))) e1 (wordTree low) 6 := (Ancestor.reg (.above .here)).right.left
  have e1w : Within (.fst (.snd (.snd (register 1)))) e1 (wordTree w) 7 := (Ancestor.reg (.above .here)).right.right.left
  have e1y : Within (.fst (.snd (.snd (.snd (.snd (.snd (register 1))))))) e1 (wordTree y) 10 := (Ancestor.reg (.above .here)).right.right.right.right.right.left
  have w1 := multiply_counted e1A e1low e1w e1y (size (v:=wy.2) (by omega))
  have h1 : Within (multiplyCode (.fst (register 1)) (.fst (.snd (register 1))) (.fst (.snd (.snd (register 1)))) (.fst (.snd (.snd (.snd (.snd (.snd (register 1)))))))) e1 (runTree wordTree wy) (F*wy.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F liftWork multiplyWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right wy.2 m
    exact w1.mono (by
      change 5+6+7+10+multiplyWork B*wy.2+5 ≤ F*wy.2+350
      omega)
  let e2 := push (runTree wordTree wy) (sequence (liftOps.drop 2) liftFinish) e1
  have e2A : Within (.fst (register 2)) e2 (num A) 7 := (Ancestor.reg (.above (.above .here))).left
  have e2c : Within (.fst (.snd (.snd (.snd (register 2))))) e2 (wordTree c) 10 := (Ancestor.reg (.above (.above .here))).right.right.right.left
  have e2yy : Within (.fst (register 1)) e2 (wordTree yy.1) 5 := (Ancestor.reg (.above .here)).left
  have w2 := sub_counted e2A e2c e2yy (size (v:=first.2) (by omega))
  have h2 : Within (subCode (.fst (register 2)) (.fst (.snd (.snd (.snd (register 2))))) (.fst (register 1))) e2 (runTree wordTree first) (F*first.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F liftWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right first.2 m
    exact w2.mono (by
      change 7+10+5+(2*wordWork B)*first.2+5 ≤ F*first.2+350
      omega)
  let e3 := push (runTree wordTree first) (sequence (liftOps.drop 3) liftFinish) e2
  have e3A : Within (.fst (register 3)) e3 (num A) 9 := (Ancestor.reg (.above (.above (.above .here)))).left
  have e3first : Within (.fst (register 0)) e3 (wordTree first.1) 3 := (Ancestor.reg .here).left
  have e3wy : Within (.fst (register 1)) e3 (wordTree wy.1) 5 := (Ancestor.reg (.above .here)).left
  have w3 := sub_counted e3A e3first e3wy (size (v:=defect.2) (by omega))
  have h3 : Within (subCode (.fst (register 3)) (.fst (register 0)) (.fst (register 1))) e3 (runTree wordTree defect) (F*defect.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F liftWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right defect.2 m
    exact w3.mono (by
      change 9+3+5+(2*wordWork B)*defect.2+5 ≤ F*defect.2+350
      omega)
  let e4 := push (runTree wordTree defect) (sequence (liftOps.drop 4) liftFinish) e3
  have e4A : Within (.fst (register 4)) e4 (num A) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).left
  have e4low : Within (.fst (.snd (register 4))) e4 (wordTree low) 12 := (Ancestor.reg (.above (.above (.above (.above .here))))).right.left
  have e4defect : Within (.fst (register 0)) e4 (wordTree defect.1) 3 := (Ancestor.reg .here).left
  have e4b : Within (.snd (.snd (.snd (.snd (.snd (.snd (register 4))))))) e4 (wordTree b) 16 := (Ancestor.reg (.above (.above (.above (.above .here))))).right.right.right.right.right.right
  have w4 := multiply_counted e4A e4low e4defect e4b (size (v:=correction.2) (by omega))
  have h4 : Within (multiplyCode (.fst (register 4)) (.fst (.snd (register 4))) (.fst (register 0)) (.snd (.snd (.snd (.snd (.snd (.snd (register 4)))))))) e4 (runTree wordTree correction) (F*correction.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F liftWork multiplyWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right correction.2 m
    exact w4.mono (by
      change 11+12+3+16+multiplyWork B*correction.2+5 ≤ F*correction.2+350
      omega)
  let e5 := push (runTree wordTree correction) (sequence (liftOps.drop 5) liftFinish) e4
  have e5A : Within (.fst (register 5)) e5 (num A) 13 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).left
  have e5y : Within (.fst (.snd (.snd (.snd (.snd (.snd (register 5))))))) e5 (wordTree y) 18 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).right.right.right.right.right.left
  have e5correction : Within (.fst (register 0)) e5 (wordTree correction.1) 3 := (Ancestor.reg .here).left
  have w5 := add_counted e5A e5y e5correction (size (v:=u.2) (by omega))
  have h5 : Within (addWord (.fst (register 5)) (.fst (.snd (.snd (.snd (.snd (.snd (register 5))))))) (.fst (register 0))) e5 (runTree wordTree u) (F*u.2+350) := by
    have m : wordWork B≤F := by
      unfold F liftWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right u.2 m
    exact w5.mono (by
      change 13+18+3+wordWork B*u.2+5 ≤ F*u.2+350
      omega)
  let e6 := push (runTree wordTree u) (sequence (liftOps.drop 6) liftFinish) e5
  have e6A : Within (.fst (register 6)) e6 (num A) 15 := (Ancestor.reg (.above (.above (.above (.above (.above (.above .here))))))).left
  have e6u : Within (.fst (register 0)) e6 (wordTree u.1) 3 := (Ancestor.reg .here).left
  have w6 := scale_counted e6A (Within.literal (y:=integer 2)) e6u (size (v:=doubled.2) (by omega))
  have h6 : Within (scaleCode (.fst (register 6)) (signed 2) (.fst (register 0))) e6 (runTree wordTree doubled) (F*doubled.2+350) := by
    have m : wordWork B≤F := by
      unfold F liftWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right doubled.2 m
    exact w6.mono (by
      change 15+15+1+3+wordWork B*doubled.2 ≤ F*doubled.2+350
      omega)
  let e7 := push (runTree wordTree doubled) (sequence (liftOps.drop 7) liftFinish) e6
  have e7A : Within (.fst (register 7)) e7 (num A) 17 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above .here)))))))).left
  have e7doubled : Within (.fst (register 0)) e7 (wordTree doubled.1) 3 := (Ancestor.reg .here).left
  have e7w : Within (.fst (.snd (.snd (register 7)))) e7 (wordTree w) 19 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above .here)))))))).right.right.left
  have w7 := add_counted e7A e7doubled e7w (size (v:=derivative.2) (by omega))
  have h7 : Within (addWord (.fst (register 7)) (.fst (register 0)) (.fst (.snd (.snd (register 7))))) e7 (runTree wordTree derivative) (F*derivative.2+350) := by
    have m : wordWork B≤F := by
      unfold F liftWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right derivative.2 m
    exact w7.mono (by
      change 17+3+19+wordWork B*derivative.2+5 ≤ F*derivative.2+350
      omega)
  let e8 := push (runTree wordTree derivative) (sequence (liftOps.drop 8) liftFinish) e7
  have e8A : Within (.fst (register 8)) e8 (num A) 19 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))).left
  have e8low : Within (.fst (.snd (register 8))) e8 (wordTree low) 20 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))).right.left
  have e8derivative : Within (.fst (register 0)) e8 (wordTree derivative.1) 3 := (Ancestor.reg .here).left
  have e8b : Within (.snd (.snd (.snd (.snd (.snd (.snd (register 8))))))) e8 (wordTree b) 24 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))).right.right.right.right.right.right
  have w8 := multiply_counted e8A e8low e8derivative e8b (size (v:=db.2) (by omega))
  have h8 : Within (multiplyCode (.fst (register 8)) (.fst (.snd (register 8))) (.fst (register 0)) (.snd (.snd (.snd (.snd (.snd (.snd (register 8)))))))) e8 (runTree wordTree db) (F*db.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F liftWork multiplyWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right db.2 m
    exact w8.mono (by
      change 19+20+3+24+multiplyWork B*db.2+5 ≤ F*db.2+350
      omega)
  let e9 := push (runTree wordTree db) (sequence (liftOps.drop 9) liftFinish) e8
  have e9A : Within (.fst (register 9)) e9 (num A) 21 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).left
  have e9low : Within (.fst (.snd (register 9))) e9 (wordTree low) 22 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).right.left
  have w9 := initial_debit_counted 2 e9A e9low (size (v:=two.2) (by omega))
  have h9 : Within (initialDebit (.fst (register 9)) (.fst (.snd (register 9))) 2) e9 (runTree wordTree two) (F*two.2+350) := by
    have m : feeBook B≤F := by
      unfold F liftWork
      omega
    have priced := Nat.mul_le_mul_right two.2 m
    exact w9.mono (by
      change 21+22+feeBook B*two.2 ≤ F*two.2+350
      omega)
  let e10 := push (runTree wordTree two) (sequence (liftOps.drop 10) liftFinish) e9
  have e10A : Within (.fst (register 10)) e10 (num A) 23 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))).left
  have e10two : Within (.fst (register 0)) e10 (wordTree two.1) 3 := (Ancestor.reg .here).left
  have e10db : Within (.fst (register 1)) e10 (wordTree db.1) 5 := (Ancestor.reg (.above .here)).left
  have w10 := sub_counted e10A e10two e10db (size (v:=err.2) (by omega))
  have h10 : Within (subCode (.fst (register 10)) (.fst (register 0)) (.fst (register 1))) e10 (runTree wordTree err) (F*err.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F liftWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right err.2 m
    exact w10.mono (by
      change 23+3+5+(2*wordWork B)*err.2+5 ≤ F*err.2+350
      omega)
  let e11 := push (runTree wordTree err) (sequence (liftOps.drop 11) liftFinish) e10
  have e11A : Within (.fst (register 11)) e11 (num A) 25 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))).left
  have e11low : Within (.fst (.snd (register 11))) e11 (wordTree low) 26 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))).right.left
  have e11b : Within (.snd (.snd (.snd (.snd (.snd (.snd (register 11))))))) e11 (wordTree b) 30 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))).right.right.right.right.right.right
  have e11err : Within (.fst (register 0)) e11 (wordTree err.1) 3 := (Ancestor.reg .here).left
  have w11 := multiply_counted e11A e11low e11b e11err (size (v:=v.2) (by omega))
  have h11 : Within (multiplyCode (.fst (register 11)) (.fst (.snd (register 11))) (.snd (.snd (.snd (.snd (.snd (.snd (register 11))))))) (.fst (register 0))) e11 (runTree wordTree v) (F*v.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F liftWork multiplyWork wordWork itemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right v.2 m
    exact w11.mono (by
      change 25+26+30+3+multiplyWork B*v.2+5 ≤ F*v.2+350
      omega)
  let e12 := push (runTree wordTree v) (sequence (liftOps.drop 12) liftFinish) e11
  have e12A : Within (.fst (register 12)) e12 (num A) 27 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))))).left
  have e12q : Within (.fst (.snd (.snd (.snd (.snd (register 12)))))) e12 (integer q) 31 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))))).right.right.right.right.left
  have w12 := mul_int_paid e12A e12q e12q (size (v:=next.2) (by omega))
  have h12 : Within (mulIntPaid (.fst (register 12)) (.fst (.snd (.snd (.snd (.snd (register 12)))))) (.fst (.snd (.snd (.snd (.snd (register 12))))))) e12 (runTree integer next) (F*next.2+350) := by
    have m : feeBook B+100≤F := by
      unfold F liftWork
      omega
    have priced := Nat.mul_le_mul_right next.2 m
    exact w12.mono (by
      change 27+31+31+31+31+(feeBook B+100)*next.2+1 ≤ F*next.2+350
      omega)
  let e13 := push (runTree integer next) (sequence (liftOps.drop 13) liftFinish) e12
  have e13A : Within (.fst (register 13)) e13 (num A) 29 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))))).left
  have e13next : Within (.fst (register 0)) e13 (integer next.1) 3 := (Ancestor.reg .here).left
  have e13u : Within (.fst (register 7)) e13 (wordTree u.1) 17 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above .here)))))))).left
  have w13 := center_counted e13A e13next e13u (size (v:=root.2) (by omega))
  have h13 : Within (centerCode (.fst (register 13)) (.fst (register 0)) (.fst (register 7))) e13 (runTree wordTree root) (F*root.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F liftWork divideWordWork divideItemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right root.2 m
    exact w13.mono (by
      change 29+29+3+17+divideWordWork B*root.2 ≤ F*root.2+350
      omega)
  let e14 := push (runTree wordTree root) (sequence (liftOps.drop 14) liftFinish) e13
  have e14A : Within (.fst (register 14)) e14 (num A) 31 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))))))).left
  have e14next : Within (.fst (register 1)) e14 (integer next.1) 5 := (Ancestor.reg (.above .here)).left
  have e14v : Within (.fst (register 2)) e14 (wordTree v.1) 7 := (Ancestor.reg (.above (.above .here))).left
  have w14 := center_counted e14A e14next e14v (size (v:=inverse.2) (by omega))
  have h14 : Within (centerCode (.fst (register 14)) (.fst (register 1)) (.fst (register 2))) e14 (runTree wordTree inverse) (F*inverse.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F liftWork divideWordWork divideItemWork loopOver
      omega
    have priced := Nat.mul_le_mul_right inverse.2 m
    exact w14.mono (by
      change 31+31+5+7+divideWordWork B*inverse.2 ≤ F*inverse.2+350
      omega)
  let e15 := push (runTree wordTree inverse) (sequence (liftOps.drop 15) liftFinish) e14
  have ret_next : Within (.fst (register 2)) e15 (integer next.1) 7 := (Ancestor.reg (.above (.above .here))).left
  have ret_root : Within (.fst (register 1)) e15 (wordTree root.1) 5 := (Ancestor.reg (.above .here)).left
  have ret_inverse : Within (.fst (register 0)) e15 (wordTree inverse.1) 3 := (Ancestor.reg .here).left
  have fee_yy : Within (.snd (register 14)) e15 (num yy.2) 31 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))))))).right
  have fee_wy : Within (.snd (register 13)) e15 (num wy.2) 29 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))))).right
  have fee_first : Within (.snd (register 12)) e15 (num first.2) 27 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))))).right
  have fee_defect : Within (.snd (register 11)) e15 (num defect.2) 25 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))))).right
  have fee_correction : Within (.snd (register 10)) e15 (num correction.2) 23 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))))).right
  have fee_u : Within (.snd (register 9)) e15 (num u.2) 21 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above (.above .here)))))))))).right
  have fee_doubled : Within (.snd (register 8)) e15 (num doubled.2) 19 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above (.above .here))))))))).right
  have fee_derivative : Within (.snd (register 7)) e15 (num derivative.2) 17 := (Ancestor.reg (.above (.above (.above (.above (.above (.above (.above .here)))))))).right
  have fee_db : Within (.snd (register 6)) e15 (num db.2) 15 := (Ancestor.reg (.above (.above (.above (.above (.above (.above .here))))))).right
  have fee_err : Within (.snd (register 4)) e15 (num err.2) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).right
  have fee_v : Within (.snd (register 3)) e15 (num v.2) 9 := (Ancestor.reg (.above (.above (.above .here)))).right
  have fee_next : Within (.snd (register 2)) e15 (num next.2) 7 := (Ancestor.reg (.above (.above .here))).right
  have fee_root : Within (.snd (register 1)) e15 (num root.2) 5 := (Ancestor.reg (.above .here)).right
  have fee_inverse : Within (.snd (register 0)) e15 (num inverse.2) 3 := (Ancestor.reg .here).right
  have fee_two : Within (.snd (register 5)) e15 (num two.2) 13 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).right
  have read : Reads e15 [(.snd (register 14)),(.snd (register 13)),(.snd (register 12)),(.snd (register 11)),(.snd (register 10)),(.snd (register 9)),(.snd (register 8)),(.snd (register 7)),(.snd (register 6)),(.snd (register 4)),(.snd (register 3)),(.snd (register 2)),(.snd (register 1)),(.snd (register 0)),(.snd (register 5))] (yy.2+(wy.2+(first.2+(defect.2+(correction.2+(u.2+(doubled.2+(derivative.2+(db.2+(err.2+(v.2+(next.2+(root.2+(inverse.2+(two.2+0))))))))))))))) 256 :=
    .cons fee_yy (.cons fee_wy (.cons fee_first (.cons fee_defect (.cons fee_correction (.cons fee_u (.cons fee_doubled (.cons fee_derivative (.cons fee_db (.cons fee_err (.cons fee_v (.cons fee_next (.cons fee_root (.cons fee_inverse (.cons fee_two (.nil)))))))))))))))
  have seq : MeteredBinds F liftOps liftFinish e0 e15 (yy.2+(wy.2+(first.2+(defect.2+(correction.2+(u.2+(doubled.2+(derivative.2+(db.2+(two.2+(err.2+(v.2+(next.2+(root.2+(inverse.2+0))))))))))))))) 5280 :=
    .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 (.cons h8 (.cons h9 (.cons h10 (.cons h11 (.cons h12 (.cons h13 (.cons h14 (.nil)))))))))))))))
  have fs : (yy.2+(wy.2+(first.2+(defect.2+(correction.2+(u.2+(doubled.2+(derivative.2+(db.2+(err.2+(v.2+(next.2+(root.2+(inverse.2+(two.2+0))))))))))))))).size≤B := by
    simpa only [total, Nat.add_assoc, Nat.add_zero] using fit'
  have answer := Within.mk (Within.mk ret_next (Within.mk ret_root ret_inverse)) (read.run fs)
  have full := seq.run answer
  have commuted : (yy.2+(wy.2+(first.2+(defect.2+(correction.2+(u.2+(doubled.2+(derivative.2+(db.2+(two.2+(err.2+(v.2+(next.2+(root.2+(inverse.2+0))))))))))))))) = total := by
    simp only [total,Nat.add_zero]
    ac_rfl
  have bills : (yy.2+(wy.2+(first.2+(defect.2+(correction.2+(u.2+(doubled.2+(derivative.2+(db.2+(err.2+(v.2+(next.2+(root.2+(inverse.2+(two.2+0))))))))))))))) = total := by
    simp only [total,Nat.add_assoc,Nat.add_zero]
  have result : liftRun A low w c (q,y,b) = ((next.1,root.1,inverse.1),total) := rfl
  change Within liftLoop e0 (runTree stateTree ((next.1,root.1,inverse.1),total)) (liftBilling B*total)
  have pos : 0<total := by
    have z := dimension_length A low.length
    change low.length+1≤two.2 at z
    dsimp only [total]
    omega
  have extra := Nat.le_mul_of_pos_right (2000*B+10000) pos
  have paid : F*total+5280+(7+(5+3+1)+1+(256+15*(80*B+24))+1)≤liftBilling B*total := by
    rw [liftBilling,Nat.add_assoc (liftWork B) (2000*B) 10000]
    change _≤(F+(2000*B+10000))*total
    rw [Nat.add_mul]
    omega
  have cost : F*(yy.2+(wy.2+(first.2+(defect.2+(correction.2+(u.2+(doubled.2+(derivative.2+(db.2+(two.2+(err.2+(v.2+(next.2+(root.2+(inverse.2+0)))))))))))))))+
      5280+(7+(5+3+1)+1+(256+15*(80*B+24))+1)≤liftBilling B*total := by
    exact (congrArg (fun n => F*n+5280+(7+(5+3+1)+1+(256+15*(80*B+24))+1)) commuted).le.trans paid
  have returnValue : (T.pair (stateTree (next.1,root.1,inverse.1))
      (num (yy.2+(wy.2+(first.2+(defect.2+(correction.2+(u.2+(doubled.2+(derivative.2+(db.2+(err.2+(v.2+(next.2+(root.2+(inverse.2+(two.2+0))))))))))))))))) =
      runTree stateTree ((next.1,root.1,inverse.1),total) :=
    congrArg (fun a => T.pair (stateTree (next.1,root.1,inverse.1)) (num a)) bills
  exact returnValue ▸ full.mono cost

theorem lift_counted {M L W C S ρ : T} {A B i j k l m : ℕ} {low w c : Word} {s : State}
    (a : Within M ρ (num A) i) (low' : Within L ρ (wordTree low) j)
    (w' : Within W ρ (wordTree w) k) (c' : Within C ρ (wordTree c) l)
    (state : Within S ρ (stateTree s) m) (fit : (liftRun A low w c s).2.size≤B) :
    Within (liftCode M L W C S) ρ (runTree stateTree (liftRun A low w c s))
      (i+j+k+l+m+liftBilling B*(liftRun A low w c s).2+6) := by
  rcases s with ⟨q,y,b⟩
  exact (Within.app Within.lam (Within.mk a (Within.mk low' (Within.mk w' (Within.mk c' state))))
    (lift_body A B low w c q y b ρ fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.lift_counted
