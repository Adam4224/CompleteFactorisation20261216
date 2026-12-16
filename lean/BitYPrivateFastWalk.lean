module

public import BitYPrivateFastNode
public import BitYPrivateTreeCost
public import BitScreenArithmeticGate
import all BitCantorPaidTreeBound

@[expose] public section

/-! The fast residual cursor uses the same cofactor potential and exact
tree representation as the genus cursor, with the elliptic node closure. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallFactorStreamedTrials (Input ret thenRead)
open BitCantorPaidTreeBound (potential)
open private positive from BitCantorPaidTreeBound

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def treeKernel : T :=
  let h := T.fst .arg
  let a := T.fst (.snd .arg)
  let w := T.snd (.snd .arg)
  let y := T.fst .outer
  let L := T.fst (.snd .outer)
  let node := T.snd (.snd .outer)
  let quiet := walkPack (.literal .nil) w
  let exhausted := walkPack (.mk (.literal (.tag 1)) a) w
  let same := T.app (.app eqCode a) (.literal (num 1))
  let next := T.app node (.mk a (.mk y (.mk L w)))
  .branch same (.branch h exhausted (.app (.lam treeAfter) next)) quiet

noncomputable def fastParams (B y L : ℕ) (test : T) : T :=
  .pair (num y) (.pair (num L) (.pair fastNode (.pair (num B) test)))

noncomputable def fastFrame (B y L h a : ℕ) (w : List Bool) (test : T) : T :=
  .pair (walkState h a w) (.pair treeKernel (fastParams B y L test))

theorem fast_walk_one (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (B y L h : ℕ) (pos : 0<(1:ℕ)) (w : List Bool) :
    BitScreenArithmeticGate.walkInput rh grh test B y L h 1 pos w = some (.one,w) := by
  cases h with
  | zero => rfl
  | succ h =>
    simp only [BitScreenArithmeticGate.walkInput,BitScreenArithmeticCursor.nodeInput,
      SmallFactorLiteralPrepare.prepareWith,dif_pos (show (1:ℕ)=1 from rfl),dite_true,
      SmallFactorStreamedWalk.afterInput,thenRead,ret]

theorem fast_walk_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (fn : T) {fee F N H : ℕ} (B y L : ℕ)
    (tests : ∀ r≤FastEllipticSchedule.width y+1, Call fn (num r) (.bit (test r)) fee)
    (prices : ∀ b≤N, fastNodePrice ⟨b,y,L,B⟩ fee+walkWork b H+300≤F)
    (h a : ℕ) (hh : h≤H) (ha : a≤N) (pos : 0<a) (w : List Bool) :
    Within treeKernel (fastFrame B y L h a w fn)
      (treeTape (BitScreenArithmeticGate.walkInput rh grh test B y L h a pos w)) (potential a*F) := by
  induction h generalizing a w with
  | zero =>
    let env := fastFrame B y L 0 a w fn
    have aRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have ready : Within (.fst .arg) env .nil 3 := num_zero ▸ Within.arg.left
    have same := eq_apply aRep (Within.literal (y := num 1))
    have oneWidth : min a.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
    have allowed := prices a ha
    have enough := Nat.mul_le_mul_right F (positive a)
    rw [Nat.one_mul] at enough
    rw [BitScreenArithmeticGate.walkInput,SmallFactorDispatcher.leaf]
    by_cases one : a=1
    · rw [dite_eq_left one]
      rw [decide_eq_true one] at same
      have cast : smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)=.nil :=
        smallTree_cast one.symm _
      change Within treeKernel env (.pair (.pair (smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)) (.bits w)) .nil) _
      rw [cast]
      refine (Within.yes same (walkPack_counted (Within.literal (y := .nil)) tape)).mono ?_
      omega
    · rw [dite_eq_right one]
      rw [decide_eq_false one] at same
      have exhausted := walkPack_counted (Within.mk (Within.literal (y := .tag 1)) aRep) tape
      refine (Within.no same (Within.no ready exhausted)).mono ?_
      omega
  | succ h ih =>
    let env := fastFrame B y L (h+1) a w fn
    have aRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have ready : Within (.fst .arg) env (num (h+1)) 3 := Within.arg.left
    have same := eq_apply aRep (Within.literal (y := num 1))
    have oneWidth : min a.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
    have allowed := prices a ha
    have enough := Nat.mul_le_mul_right F (positive a)
    rw [Nat.one_mul] at enough
    by_cases one : a=1
    · subst a
      rw [fast_walk_one]
      rw [decide_eq_true rfl] at same
      refine (Within.yes same (walkPack_counted (Within.literal (y := .nil)) tape)).mono ?_
      omega
    · rw [BitScreenArithmeticGate.walkInput]
      rw [decide_eq_false one] at same
      have calls (b : ℕ) (p : 0<b) (lt : b<a) (t : List Bool) :
          Call (.pair treeKernel (fastParams B y L fn)) (walkState h b t)
            (treeTape (BitScreenArithmeticGate.walkInput rh grh test B y L h b p t)) (potential b*F) :=
        ⟨treeKernel,fastParams B y L fn,rfl,ih b (by omega) (lt.le.trans ha) p t⟩
      have yRep : Within (.fst .outer) env (num y) 4 := Within.outer.left
      have lRep : Within (.fst (.snd .outer)) env (num L) 5 := Within.outer.right.left
      have node : Within (.snd (.snd .outer)) env (.pair fastNode (.pair (num B) fn)) 5 := Within.outer.right.right
      have reached := (fast_node_counted rh grh ⟨a,y,L,B⟩ test tests pos w).run node
        (Within.mk aRep (Within.mk yRep (Within.mk lRep tape)))
      let result := BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos w
      have next := tree_after_counted calls w result
      have fuel : walkWork a (h+1) ≤ walkWork a H := by
        have size := Nat.size_le_size hh
        unfold walkWork
        omega
      have keep : potential a*F=(potential a-1)*F+F := by
        conv_lhs => rw [show potential a=potential a-1+1 by have := positive a; omega]
        rw [Nat.add_mul,Nat.one_mul]
      have eq : (thenRead (BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos)
          (SmallFactorStreamedWalk.afterInput (BitScreenArithmeticGate.walkInput rh grh test B y L h))) w=
          treeReply (BitScreenArithmeticGate.walkInput rh grh test B y L h) result := by
        unfold thenRead treeReply result
        cases BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos w <;> rfl
      rw [eq,keep]
      refine (Within.no same (Within.positive ready (Nat.succ_pos h) (Within.app Within.lam reached next))).mono ?_
      omega

end BitYPrivate
