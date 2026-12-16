module

public import BitYPrivateTree
import all BitCantorPaidTreeBound

@[expose] public section

/-! Price the full-tree cursor by its logarithmic cofactor potential.
The continuation consumes the left child's returned suffix exactly once. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open SmallFactorStreamedTrials (Input thenRead transform ret)
open BitCantorPaidTreeBound (potential)
open private split_room power_room positive from BitCantorPaidTreeBound

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem divide_runtime {a b : ℕ} {A B ρ : T} {i j : ℕ}
    (ha : Within A ρ (num a) i) (hb : Within B ρ (num b) j) :
    Within (.app (.app divCode A) B) ρ (num (a/b)) (i+j+a.size*(159*a.size+192)+31) := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨q,hq,hb⟩ := hb
  obtain ⟨n,le,ev⟩ := BitYArithmetic.div_counted ha hb
  have cap : BitYArithmetic.divCost a b≤a.size*(159*a.size+192) := by
    unfold BitYArithmetic.divCost
    gcongr
    exact min_le_left _ _
  exact ⟨n,by omega,ev⟩

private theorem reply_divide {a : ℕ} (kid : TreeKid) (d : SmallFactorBranch.Divisor a)
    (lp : 0<d.val) (rp : 0<a/d.val) (t : List Bool) :
    treeTape (treeReply kid (some (.divide d,t))) =
      treeTape ((kid d.val lp t).bind (fun (l,w) => (kid (a/d.val) rp w).map
        (fun (r,last) => (SmallPart.Tree.split d.property.1 (divideFacts d).1 l r,last)))) := by
  unfold treeReply SmallFactorStreamedWalk.afterInput thenRead
  cases left : kid d.val lp t with
  | none => simp only [left,Option.bind_none,treeTape]
  | some r =>
    obtain ⟨l,w⟩ := r
    simp only [left,Option.bind_some,transform,thenRead]
    cases right : kid (a/d.val) rp w with
    | none => rfl
    | some r =>
      obtain ⟨x,last⟩ := r
      simp only [Option.map_some,ret,treeTape,joined,smallTree_cast]

private theorem reply_power {a : ℕ} (kid : TreeKid) (p : SmallFactorPreparation.Power a)
    (pos : 0<p.base) (t : List Bool) :
    treeTape (treeReply kid (some (.compress p,t))) =
      treeTape ((kid p.base pos t).map (fun (r,w) => (SmallPart.Tree.power r (p.exponent-1),w))) := by
  unfold treeReply SmallFactorStreamedWalk.afterInput transform thenRead
  cases child : kid p.base pos t with
  | none => simp only [child,Option.map_none,treeTape]
  | some r =>
    obtain ⟨x,w⟩ := r
    simp only [child,Option.map_some,ret,treeTape,powered,smallTree_cast]

theorem tree_after_counted {h a F : ℕ} {ρ cap : T} {kid : TreeKid}
    (calls : ∀ b (pos : 0<b), b<a → ∀ t,
      Call (.pair ρ cap) (walkState h b t) (treeTape (kid b pos t)) (potential b*F))
    (w : List Bool) (r : Option (Outcome a × List Bool)) :
    Within treeAfter (.pair (nodeTree r) (.pair treeAfter
      (.pair (walkState (h+1) a w) (.pair ρ cap))))
      (treeTape (treeReply kid r)) ((potential a-1)*F+walkWork a (h+1)) := by
  cases r with
  | none =>
    refine (Within.no Within.arg Within.literal).mono ?_
    unfold walkWork
    omega
  | some p =>
    obtain ⟨o,t⟩ := p
    let env := T.pair (nodeTree (some (o,t))) (.pair treeAfter
      (.pair (walkState (h+1) a w) (.pair ρ cap)))
    have arg : Within .arg env (nodeTree (some (o,t))) 2 := Within.arg
    have tag : Within (.fst (.fst (.fst .arg))) env (outcomeTree o).left 5 := arg.left.left.fst
    have ans := arg.left.left
    have tape : Within (.snd (.fst .arg)) env (.bits t) 4 := arg.left.right
    have quiet := walkPack_counted (Within.literal (y := .nil)) tape
    have call : Within (.snd .outer) env (.pair ρ cap) 4 := Within.outer.right
    have aRep : Within (.fst (.snd (.fst .outer))) env (num a) 6 := Within.outer.left.right.left
    have hRep : Within (.fst (.fst .outer)) env (num (h+1)) 5 := Within.outer.left.left
    have child := pred_visit hRep
    rw [Nat.add_sub_cancel] at child
    change Within treeAfter env _ _
    cases o with
    | one eq =>
      have cast : smallTree (eq ▸ SmallPart.Tree.one : SmallPart.Tree a)=.nil :=
        smallTree_cast eq.symm _
      change Within treeAfter env (.pair (.pair (smallTree (eq ▸ SmallPart.Tree.one : SmallPart.Tree a)) (.bits t)) .nil) _
      rw [cast]
      refine (Within.yes arg (Within.no tag quiet)).mono ?_
      unfold walkWork
      omega
    | prime proof =>
      have prime := walkPack_counted (Within.mk (Within.literal (y := .tag 0)) aRep) tape
      refine (Within.yes arg (Within.yes tag (Within.no tag.snd prime))).mono ?_
      unfold walkWork
      omega
    | exhausted proof =>
      have exhausted := walkPack_counted (Within.mk (Within.literal (y := .tag 1)) aRep) tape
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.yes tag.snd.snd
        (Within.yes tag.snd.snd.snd exhausted))))).mono ?_
      unfold walkWork
      omega
    | divide dv =>
      have divisor : Within (.fst (.snd (.fst (.fst .arg)))) env (num dv.val) 6 := ans.right.left
      have lp : 0<dv.val := by have := dv.property.1; omega
      have rp : 0<a/dv.val := by have := (divideFacts dv).1; omega
      have left := (calls dv.val lp dv.property.2.1 t).run call (Within.mk child (Within.mk divisor tape))
      have rhs := tree_second_counted (calls (a/dv.val) rp (divideFacts dv).2.1)
        dv.property.1 (divideFacts dv).1 (kid dv.val lp t)
      have closure := Within.mk (Within.literal (y := treeSecond))
        (Within.mk call (Within.mk child (Within.mk divisor (divide_runtime aRep divisor))))
      have room : potential dv.val+potential (a/dv.val) ≤ potential a-1 := by have := split_room dv; omega
      have fit := Nat.mul_le_mul_right F room
      rw [Nat.add_mul] at fit
      rw [reply_divide kid dv lp rp t]
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.no tag.snd.snd
        (Within.app closure left rhs))))).mono ?_
      unfold walkWork
      omega
    | compress p =>
      have base : Within (.fst (.fst (.snd (.fst (.fst .arg))))) env (num p.base) 7 := ans.right.left.left
      have e : Within (.fst (.snd (.fst (.snd (.fst (.fst .arg)))))) env (num p.exponent) 8 := ans.right.left.right.left
      have exp := pred_visit e
      have pos : 0<p.base := by have := p.base_ge; omega
      have work := (calls p.base pos p.base_lt t).run call (Within.mk child (Within.mk base tape))
      have room : potential p.base≤potential a-1 := by have := power_room p; omega
      have fit := Nat.mul_le_mul_right F room
      have expWidth : p.exponent.size≤a.size := Nat.size_le_size (calc
        _ ≤ 2^p.exponent := (Nat.lt_two_pow_self (n := p.exponent)).le
        _ ≤ p.base^p.exponent := Nat.pow_le_pow_left p.base_ge _
        _ = a := p.eqn)
      rw [reply_power kid p pos t]
      have fn := Within.mk (Within.literal (y := treePowered)) (Within.mk base exp)
      have sub := Within.app fn work (tree_power_counted (p.exponent-1) (kid p.base pos t))
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.yes tag.snd.snd
        (Within.no tag.snd.snd.snd sub))))).mono ?_
      unfold walkWork
      omega

theorem tree_run_reply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (trial : BitScreenArithmeticGenusPrefix.Trial) (y L h a : ℕ) (pos : 0<a) (one : a≠1) (w : List Bool) :
    BitScreenArithmeticGenusPrefix.run rh grh trial y L (h+1) a pos w =
      treeReply (BitScreenArithmeticGenusPrefix.run rh grh trial y L h)
        (BitScreenArithmeticGenusPrefix.node rh grh trial a y L pos w) := by
  rw [BitScreenArithmeticGenusPrefix.run,dite_eq_right one]
  unfold thenRead treeReply
  cases BitScreenArithmeticGenusPrefix.node rh grh trial a y L pos w <;> rfl

theorem tree_walk_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (trial : BitScreenArithmeticGenusPrefix.Trial) (node : T) {F N H : ℕ} (y L : ℕ)
    (cost : ℕ → ℕ)
    (doNode : ∀ b (pos : 0<b), b≤N → ∀ w,
      Call node (nodeInput b (GuardedCantorRecognition.cutoff y)
        (SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L) w)
        (nodeTree (BitScreenArithmeticGenusPrefix.node rh grh trial b y L pos w)) (cost b))
    (fee : ∀ b≤N, cost b+walkWork b H+300≤F)
    (h a : ℕ) (hh : h≤H) (ha : a≤N) (pos : 0<a) (w : List Bool) :
    Within (treeWalk node) (treeFrame node h a (GuardedCantorRecognition.cutoff y)
        (SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L) w)
      (treeTape (BitScreenArithmeticGenusPrefix.run rh grh trial y L h a pos w)) (potential a*F) := by
  let z := GuardedCantorRecognition.cutoff y
  let d := SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L
  induction h generalizing a w with
  | zero =>
    let env := treeFrame node 0 a z d w
    have aRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have ready : Within (.fst .arg) env .nil 3 := num_zero ▸ Within.arg.left
    have same := eq_apply aRep (Within.literal (y := num 1))
    have oneWidth : min a.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
    have allowed := fee a ha
    have enough := Nat.mul_le_mul_right F (positive a)
    rw [Nat.one_mul] at enough
    rw [BitScreenArithmeticGenusPrefix.run,SmallFactorDispatcher.leaf]
    by_cases one : a=1
    · rw [dite_eq_left one]
      rw [decide_eq_true one] at same
      have cast : smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)=.nil :=
        smallTree_cast one.symm _
      change Within (treeWalk node) env (.pair (.pair (smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)) (.bits w)) .nil) _
      rw [cast]
      refine (Within.yes same (walkPack_counted (Within.literal (y := .nil)) tape)).mono ?_
      omega
    · rw [dite_eq_right one]
      rw [decide_eq_false one] at same
      have exhausted := walkPack_counted (Within.mk (Within.literal (y := .tag 1)) aRep) tape
      refine (Within.no same (Within.no ready exhausted)).mono ?_
      omega
  | succ h ih =>
    let env := treeFrame node (h+1) a z d w
    have aRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have ready : Within (.fst .arg) env (num (h+1)) 3 := Within.arg.left
    have same := eq_apply aRep (Within.literal (y := num 1))
    have oneWidth : min a.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
    have allowed := fee a ha
    have enough := Nat.mul_le_mul_right F (positive a)
    rw [Nat.one_mul] at enough
    by_cases one : a=1
    · rw [BitScreenArithmeticGenusPrefix.run,dite_eq_left one]
      rw [decide_eq_true one] at same
      have cast : smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)=.nil :=
        smallTree_cast one.symm _
      change Within (treeWalk node) env (.pair (.pair (smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)) (.bits w)) .nil) _
      rw [cast]
      refine (Within.yes same (walkPack_counted (Within.literal (y := .nil)) tape)).mono ?_
      omega
    · rw [tree_run_reply rh grh trial y L h a pos one]
      rw [decide_eq_false one] at same
      have calls (b : ℕ) (p : 0<b) (lt : b<a) (t : List Bool) :
          Call (.pair (treeWalk node) (treeParams z d)) (walkState h b t)
            (treeTape (BitScreenArithmeticGenusPrefix.run rh grh trial y L h b p t)) (potential b*F) :=
        ⟨treeWalk node,treeParams z d,rfl,ih b (by omega) (lt.le.trans ha) p t⟩
      have zRep : Within (.fst .outer) env (num z) 4 := Within.outer.left
      have dRep : Within (.snd .outer) env (num d) 4 := Within.outer.right
      have reached := (doNode a pos ha w).run Within.literal
        (Within.mk aRep (Within.mk zRep (Within.mk dRep tape)))
      have next := tree_after_counted calls w (BitScreenArithmeticGenusPrefix.node rh grh trial a y L pos w)
      have fuel : walkWork a (h+1) ≤ walkWork a H := by
        have hsize := Nat.size_le_size hh
        unfold walkWork
        omega
      have keep : potential a*F=(potential a-1)*F+F := by
        conv_lhs => rw [show potential a=potential a-1+1 by have := positive a; omega]
        rw [Nat.add_mul,Nat.one_mul]
      rw [keep]
      refine (Within.no same (Within.positive ready (Nat.succ_pos h) (Within.app Within.lam reached next))).mono ?_
      omega

theorem dense_tree_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {F N H : ℕ} (y L : ℕ)
    (fee : ∀ b≤N, nodePrice b (GuardedCantorRecognition.cutoff y)
      (SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L)+walkWork b H+300≤F)
    (h a : ℕ) (hh : h≤H) (ha : a≤N) (pos : 0<a) (w : List Bool) :
    Within (treeWalk (.pair nodeCode .nil))
      (treeFrame (.pair nodeCode .nil) h a (GuardedCantorRecognition.cutoff y)
        (SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L) w)
      (treeTape (BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute y L h a pos w)) (potential a*F) := by
  apply tree_walk_counted rh grh BitCantorBudgetedTrial.execute _ y L
    (fun b => nodePrice b (GuardedCantorRecognition.cutoff y) (SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L)) _ fee h a hh ha pos w
  intro b bp _ t
  exact ⟨nodeCode,.nil,rfl,node_counted rh grh y L bp t (.pair nodeCode .nil)⟩

end BitYPrivate
