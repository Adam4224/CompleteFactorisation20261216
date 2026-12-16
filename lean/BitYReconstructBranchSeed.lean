module

public import BitYReconstructIterate
public import BitYReconstructSubtract

@[expose] public section

/-! The charged branch of the Hensel reconstruction. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run addRun scaleRun multiplyRun)
open BitPublicLiftClock (branchRun subRun quotientRun iterateRun centerRun)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

def branchRunOps : List T :=
  [multiplyCode (.fst (register 0)) (.fst (.snd (register 0))) (.fst (.snd (.snd (.snd (.snd (register 0)))))) (.fst (.snd (.snd (.snd (.snd (register 0)))))),
   subCode (.fst (register 1)) (.fst (.snd (.snd (register 1)))) (.fst (register 0)),
   quotientCode (.fst (register 2)) (signed (4)) (.fst (register 0)),
   iterateCode (.fst (register 3)) (.fst (.snd (register 3))) (.fst (.snd (.snd (.snd (.snd (register 3)))))) (.fst (register 0)) (.fst (.snd (.snd (.snd (register 3))))) (.snd (.snd (.snd (.snd (.snd (register 3)))))),
   centerCode (.fst (register 4)) (.fst (.fst (register 0))) (.fst (.snd (.fst (register 0)))),
   scaleCode (.fst (register 5)) (signed (2)) (.fst (register 0)),
   addWord (.fst (register 6)) (.fst (.snd (.snd (.snd (.snd (register 6)))))) (.fst (register 0))]

def branchRunFinish : T :=
  .mk (.fst (register 0)) (sumCode [(.snd (register 6)), (.snd (register 5)), (.snd (register 4)), (.snd (register 3)), (.snd (register 2)), (.snd (register 1)), (.snd (register 0))])

def branchRunLoop : T := sequence branchRunOps branchRunFinish

def branchRunCode (A LOW TARGET COUNT W SEED : T) : T :=
  .app (.lam branchRunLoop) (.mk A (.mk LOW (.mk TARGET (.mk COUNT (.mk W SEED)))))

def branchRunCore (B : ℕ) := iterateWork B+100
def branchRunWork (B : ℕ) := branchRunCore B+2000*B+10000

theorem branchRun_body (A B : ℕ) (low target : Word) (t : ℕ) (w y b : Word) (ρ : T)
    (fit : (branchRun A low target t w y b).2.size≤B) :
    Within branchRunLoop (push (.pair (num A) (.pair (wordTree low) (.pair (wordTree target) (.pair (num t) (.pair (wordTree w) (stateTree (2,y,b))))))) branchRunLoop ρ)
      (runTree wordTree (branchRun A low target t w y b)) (branchRunWork B*(branchRun A low target t w y b).2) := by
  let ww := multiplyRun A low w w
  let diff := subRun A target ww.1
  let c := quotientRun A 4 diff.1
  let lifted := iterateRun A low w c.1 t (2,y,b)
  let root := centerRun A lifted.1.1 lifted.1.2.1
  let twice := scaleRun A 2 root.1
  let out := addRun A w twice.1
  let e0 := push (.pair (num A) (.pair (wordTree low) (.pair (wordTree target) (.pair (num t) (.pair (wordTree w) (stateTree (2,y,b))))))) branchRunLoop ρ
  let F := branchRunCore B
  let total := ww.2+diff.2+c.2+lifted.2+root.2+twice.2+out.2
  have bound : total.size≤B := fit
  have size {f : ℕ} (h : f≤total) : f.size≤B := (Nat.size_le_size h).trans bound
  dsimp only [total] at size
  have a0A : Within (.fst (register 0)) e0 (num A) 3 := (Ancestor.reg .here).left
  have a0low : Within (.fst (.snd (register 0))) e0 (wordTree low) 4 := (Ancestor.reg .here).right.left
  have a0w : Within (.fst (.snd (.snd (.snd (.snd (register 0)))))) e0 (wordTree w) 7 := (Ancestor.reg .here).right.right.right.right.left
  have w0 := multiply_counted a0A a0low a0w a0w (size (f:=ww.2) (by omega))
  have rec0 : Within (multiplyCode (.fst (register 0)) (.fst (.snd (register 0))) (.fst (.snd (.snd (.snd (.snd (register 0)))))) (.fst (.snd (.snd (.snd (.snd (register 0))))))) e0 (runTree wordTree ww) (F*ww.2+350) := by
    have m : multiplyWork B≤F := by
      unfold F branchRunCore iterateWork liftBilling liftWork multiplyWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right ww.2 m
    exact w0.mono (by
      change 3+4+7+7+multiplyWork B*ww.2+5 ≤ F*ww.2+350
      omega)
  let e1 := push (runTree wordTree ww) (sequence (branchRunOps.drop 1) branchRunFinish) e0
  have a1A : Within (.fst (register 1)) e1 (num A) 5 := (Ancestor.reg (.above .here)).left
  have a1target : Within (.fst (.snd (.snd (register 1)))) e1 (wordTree target) 7 := (Ancestor.reg (.above .here)).right.right.left
  have a1ww : Within (.fst (register 0)) e1 (wordTree ww.1) 3 := (Ancestor.reg .here).left
  have w1 := sub_counted a1A a1target a1ww (size (f:=diff.2) (by omega))
  have rec1 : Within (subCode (.fst (register 1)) (.fst (.snd (.snd (register 1)))) (.fst (register 0))) e1 (runTree wordTree diff) (F*diff.2+350) := by
    have m : 2*wordWork B≤F := by
      unfold F branchRunCore iterateWork liftBilling liftWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right diff.2 m
    exact w1.mono (by
      change 5+7+3+(2*wordWork B)*diff.2+5 ≤ F*diff.2+350
      omega)
  let e2 := push (runTree wordTree diff) (sequence (branchRunOps.drop 2) branchRunFinish) e1
  have a2A : Within (.fst (register 2)) e2 (num A) 7 := (Ancestor.reg (.above (.above .here))).left
  have a2diff : Within (.fst (register 0)) e2 (wordTree diff.1) 3 := (Ancestor.reg .here).left
  have w2 := quotient_counted a2A (Within.literal (y:=integer (4))) a2diff (size (f:=c.2) (by omega))
  have rec2 : Within (quotientCode (.fst (register 2)) (signed (4)) (.fst (register 0))) e2 (runTree wordTree c) (F*c.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F branchRunCore iterateWork liftBilling liftWork divideWordWork divideItemWork loopOver
      omega
    have p := Nat.mul_le_mul_right c.2 m
    exact w2.mono (by
      change 7+7+1+3+divideWordWork B*c.2 ≤ F*c.2+350
      omega)
  let e3 := push (runTree wordTree c) (sequence (branchRunOps.drop 3) branchRunFinish) e2
  have a3A : Within (.fst (register 3)) e3 (num A) 9 := (Ancestor.reg (.above (.above (.above .here)))).left
  have a3low : Within (.fst (.snd (register 3))) e3 (wordTree low) 10 := (Ancestor.reg (.above (.above (.above .here)))).right.left
  have a3w : Within (.fst (.snd (.snd (.snd (.snd (register 3)))))) e3 (wordTree w) 13 := (Ancestor.reg (.above (.above (.above .here)))).right.right.right.right.left
  have a3c : Within (.fst (register 0)) e3 (wordTree c.1) 3 := (Ancestor.reg .here).left
  have a3t : Within (.fst (.snd (.snd (.snd (register 3))))) e3 (num t) 12 := (Ancestor.reg (.above (.above (.above .here)))).right.right.right.left
  have a3seed : Within (.snd (.snd (.snd (.snd (.snd (register 3)))))) e3 (stateTree (2,y,b)) 13 := (Ancestor.reg (.above (.above (.above .here)))).right.right.right.right.right
  have w3 := iterate_counted a3A a3low a3w a3c a3t a3seed (size (f:=lifted.2) (by omega))
  have rec3 : Within (iterateCode (.fst (register 3)) (.fst (.snd (register 3))) (.fst (.snd (.snd (.snd (.snd (register 3)))))) (.fst (register 0)) (.fst (.snd (.snd (.snd (register 3))))) (.snd (.snd (.snd (.snd (.snd (register 3))))))) e3 (runTree stateTree lifted) (F*lifted.2+350) := by
    have m : iterateWork B≤F := by
      unfold F branchRunCore
      omega
    have p := Nat.mul_le_mul_right lifted.2 m
    exact w3.mono (by
      change 9+10+13+3+12+13+iterateWork B*lifted.2+7 ≤ F*lifted.2+350
      omega)
  let e4 := push (runTree stateTree lifted) (sequence (branchRunOps.drop 4) branchRunFinish) e3
  have a4A : Within (.fst (register 4)) e4 (num A) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).left
  have a4liftedl : Within (.fst (.fst (register 0))) e4 (integer lifted.1.1) 4 := (Ancestor.reg .here).left.left
  have a4liftedrl : Within (.fst (.snd (.fst (register 0)))) e4 (wordTree lifted.1.2.1) 5 := (Ancestor.reg .here).left.right.left
  have w4 := center_counted a4A a4liftedl a4liftedrl (size (f:=root.2) (by omega))
  have rec4 : Within (centerCode (.fst (register 4)) (.fst (.fst (register 0))) (.fst (.snd (.fst (register 0))))) e4 (runTree wordTree root) (F*root.2+350) := by
    have m : divideWordWork B≤F := by
      unfold F branchRunCore iterateWork liftBilling liftWork divideWordWork divideItemWork loopOver
      omega
    have p := Nat.mul_le_mul_right root.2 m
    exact w4.mono (by
      change 11+11+4+5+divideWordWork B*root.2 ≤ F*root.2+350
      omega)
  let e5 := push (runTree wordTree root) (sequence (branchRunOps.drop 5) branchRunFinish) e4
  have a5A : Within (.fst (register 5)) e5 (num A) 13 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).left
  have a5root : Within (.fst (register 0)) e5 (wordTree root.1) 3 := (Ancestor.reg .here).left
  have w5 := scale_counted a5A (Within.literal (y:=integer (2))) a5root (size (f:=twice.2) (by omega))
  have rec5 : Within (scaleCode (.fst (register 5)) (signed (2)) (.fst (register 0))) e5 (runTree wordTree twice) (F*twice.2+350) := by
    have m : wordWork B≤F := by
      unfold F branchRunCore iterateWork liftBilling liftWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right twice.2 m
    exact w5.mono (by
      change 13+13+1+3+wordWork B*twice.2 ≤ F*twice.2+350
      omega)
  let e6 := push (runTree wordTree twice) (sequence (branchRunOps.drop 6) branchRunFinish) e5
  have a6A : Within (.fst (register 6)) e6 (num A) 15 := (Ancestor.reg (.above (.above (.above (.above (.above (.above .here))))))).left
  have a6w : Within (.fst (.snd (.snd (.snd (.snd (register 6)))))) e6 (wordTree w) 19 := (Ancestor.reg (.above (.above (.above (.above (.above (.above .here))))))).right.right.right.right.left
  have a6twice : Within (.fst (register 0)) e6 (wordTree twice.1) 3 := (Ancestor.reg .here).left
  have w6 := add_counted a6A a6w a6twice (size (f:=out.2) (by omega))
  have rec6 : Within (addWord (.fst (register 6)) (.fst (.snd (.snd (.snd (.snd (register 6)))))) (.fst (register 0))) e6 (runTree wordTree out) (F*out.2+350) := by
    have m : wordWork B≤F := by
      unfold F branchRunCore iterateWork liftBilling liftWork wordWork itemWork loopOver
      omega
    have p := Nat.mul_le_mul_right out.2 m
    exact w6.mono (by
      change 15+19+3+wordWork B*out.2+5 ≤ F*out.2+350
      omega)
  let e7 := push (runTree wordTree out) (sequence (branchRunOps.drop 7) branchRunFinish) e6
  have answer : Within (.fst (register 0)) e7 (wordTree out.1) 3 := (Ancestor.reg .here).left
  have fee_ww : Within (.snd (register 6)) e7 (num ww.2) 15 := (Ancestor.reg (.above (.above (.above (.above (.above (.above .here))))))).right
  have fee_diff : Within (.snd (register 5)) e7 (num diff.2) 13 := (Ancestor.reg (.above (.above (.above (.above (.above .here)))))).right
  have fee_c : Within (.snd (register 4)) e7 (num c.2) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).right
  have fee_lifted : Within (.snd (register 3)) e7 (num lifted.2) 9 := (Ancestor.reg (.above (.above (.above .here)))).right
  have fee_root : Within (.snd (register 2)) e7 (num root.2) 7 := (Ancestor.reg (.above (.above .here))).right
  have fee_twice : Within (.snd (register 1)) e7 (num twice.2) 5 := (Ancestor.reg (.above .here)).right
  have fee_out : Within (.snd (register 0)) e7 (num out.2) 3 := (Ancestor.reg .here).right
  have fees : Reads e7 [(.snd (register 6)), (.snd (register 5)), (.snd (register 4)), (.snd (register 3)), (.snd (register 2)), (.snd (register 1)), (.snd (register 0))] (ww.2+(diff.2+(c.2+(lifted.2+(root.2+(twice.2+(out.2+0))))))) 64 :=
    .cons fee_ww (.cons fee_diff (.cons fee_c (.cons fee_lifted (.cons fee_root (.cons fee_twice (.cons fee_out (.nil)))))))
  have seq : MeteredBinds F branchRunOps branchRunFinish e0 e7 (ww.2+(diff.2+(c.2+(lifted.2+(root.2+(twice.2+(out.2+0))))))) 2464 :=
    .cons rec0 (.cons rec1 (.cons rec2 (.cons rec3 (.cons rec4 (.cons rec5 (.cons rec6 (.nil)))))))
  have matchCost : (ww.2+(diff.2+(c.2+(lifted.2+(root.2+(twice.2+(out.2+0))))))) = total := by
    simp only [total,Nat.add_zero]
    try ac_rfl
  have matchBills : (ww.2+(diff.2+(c.2+(lifted.2+(root.2+(twice.2+(out.2+0))))))) = total := by
    simp only [total,Nat.add_assoc,Nat.add_zero]
  have paid := fees.run (matchBills.symm ▸ bound)
  have full := seq.run (Within.mk answer paid)
  rw [matchCost] at full
  have r : branchRun A low target t w y b = (out.1,total) := rfl
  rw [r]
  have pos : 0<total := by
    have h := iterate_count_le_bill A low w c.1 t (2,y,b)
    change t+1≤lifted.2 at h
    dsimp only [total]
    omega
  have room := Nat.le_mul_of_pos_right (2000*B+10000) pos
  refine full.mono ?_
  change F*total+2464+(3+(64+7*(80*B+24))+1)≤branchRunWork B*total
  rw [branchRunWork,Nat.add_assoc (branchRunCore B) (2000*B) 10000]
  change _≤(F+(2000*B+10000))*total
  rw [Nat.add_mul]
  omega

theorem branch_run_counted {M L P I W Y C ρ : T} {A B i j k l m n o t : ℕ} {low target w y b : Word}
    (a : Within M ρ (num A) i) (low' : Within L ρ (wordTree low) j)
    (target' : Within P ρ (wordTree target) k) (t' : Within I ρ (num t) l) (w' : Within W ρ (wordTree w) m)
    (y' : Within Y ρ (wordTree y) n) (b' : Within C ρ (wordTree b) o)
    (fit : (branchRun A low target t w y b).2.size≤B) :
    Within (branchRunCode M L P I W (.mk (signed 2) (.mk Y C))) ρ (runTree wordTree (branchRun A low target t w y b))
      (i+j+k+l+m+n+o+branchRunWork B*(branchRun A low target t w y b).2+10) := by
  have state : Within (.mk (signed 2) (.mk Y C)) ρ (stateTree (2,y,b)) (1+(n+o+1)+1) :=
    Within.mk Within.literal (Within.mk y' b')
  exact (Within.app Within.lam (Within.mk a (Within.mk low' (Within.mk target' (Within.mk t' (Within.mk w' state)))))
    (branchRun_body A B low target t w y b ρ fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.branch_run_counted
