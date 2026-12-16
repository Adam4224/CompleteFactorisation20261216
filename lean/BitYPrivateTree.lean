module

public import BitYPreWalkCost
public import BitXCodeSmallTree
import all BitCantorPaidTreeBound

@[expose] public section

/-! Full cofactor trees for the private reports. The cursor shares
each completed subtree and visits only the reached children. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open SmallFactorStreamedTrials (Input thenRead transform ret)
open BitCantorPaidTreeBound (potential)
open private split_room power_room positive from BitCantorPaidTreeBound

set_option maxRecDepth 12000

def treeTape {n : ℕ} : Option (SmallPart.Tree n × List Bool) → T
  | none => .nil
  | some (t,w) => .pair (.pair (smallTree t) (.bits w)) .nil

theorem smallTree_cast {a b : ℕ} (eq : a=b) (t : SmallPart.Tree a) :
    smallTree (eq ▸ t) = smallTree t := by subst b; rfl

def joinChildren (a l b r : T) : T :=
  .mk (.literal (.tag 2)) (.mk (.mk a l) (.mk b r))

def powerChild (a t j : T) : T := .mk (.literal (.tag 3)) (.mk (.mk a t) j)

def treeJoin : T :=
  let left := T.fst .outer
  let r := T.fst .arg
  .branch .arg (.literal .nil)
    (walkPack (joinChildren (.fst left) (.snd left) (.snd .outer) (.fst r)) (.snd r))

def treePowered : T :=
  let r := T.fst .arg
  .branch .arg (.literal .nil)
    (walkPack (powerChild (.fst .outer) (.fst r) (.snd .outer)) (.snd r))

def treeSecond : T :=
  let call := T.fst .outer
  let h := T.fst (.snd .outer)
  let left := T.fst (.snd (.snd .outer))
  let right := T.snd (.snd (.snd .outer))
  let result := T.fst .arg
  let closure := T.mk (.literal treeJoin) (.mk (.mk left (.fst result)) right)
  let next := T.app call (.mk h (.mk right (.snd result)))
  .branch .arg (.literal .nil) (.app closure next)

theorem tree_join_counted {a b : ℕ} (l : SmallPart.Tree a) (r : Option (SmallPart.Tree b × List Bool))
    (ha : 2≤a) (hb : 2≤b) :
    Within treeJoin (.pair (treeTape r) (.pair treeJoin (.pair (.pair (num a) (smallTree l)) (num b))))
      (treeTape (r.map (fun (u,t) => (SmallPart.Tree.split ha hb l u,t)))) 50 := by
  cases r with
  | none => exact (Within.no Within.arg Within.literal).mono (by decide)
  | some p =>
    obtain ⟨r,t⟩ := p
    refine (Within.yes Within.arg (walkPack_counted
      (Within.mk Within.literal (Within.mk (Within.mk Within.outer.left.left Within.outer.left.right)
        (Within.mk Within.outer.right Within.arg.left.left))) Within.arg.left.right)).mono ?_
    decide

theorem tree_power_counted {a : ℕ} (j : ℕ) (r : Option (SmallPart.Tree a × List Bool)) :
    Within treePowered (.pair (treeTape r) (.pair treePowered (.pair (num a) (num j))))
      (treeTape (r.map (fun (t,w) => (SmallPart.Tree.power t j,w)))) 50 := by
  cases r with
  | none => exact (Within.no Within.arg Within.literal).mono (by decide)
  | some p =>
    obtain ⟨r,t⟩ := p
    refine (Within.yes Within.arg (walkPack_counted
      (Within.mk Within.literal (Within.mk (Within.mk Within.outer.left Within.arg.left.left)
        Within.outer.right)) Within.arg.left.right)).mono ?_
    decide

theorem tree_second_counted {call : T} {h a b : ℕ} {out : Input (SmallPart.Tree b)} {price : ℕ}
    (run : ∀ w, Call call (walkState h b w) (treeTape (out w)) price)
    (ha : 2≤a) (hb : 2≤b) (first : Option (SmallPart.Tree a × List Bool)) :
    Within treeSecond (.pair (treeTape first)
      (.pair treeSecond (.pair call (.pair (num h) (.pair (num a) (num b))))))
      (treeTape (first.bind (fun (l,w) => (out w).map (fun (r,t) => (SmallPart.Tree.split ha hb l r,t)))))
      (price+110) := by
  cases first with
  | none => exact (Within.no Within.arg Within.literal).mono (by omega)
  | some p =>
    obtain ⟨l,w⟩ := p
    let env := T.pair (treeTape (some (l,w)))
      (.pair treeSecond (.pair call (.pair (num h) (.pair (num a) (num b)))))
    have arg : Within .arg env (treeTape (some (l,w))) 2 := Within.arg
    have self : Within (.fst .outer) env call 4 := Within.outer.left
    have fuel : Within (.fst (.snd .outer)) env (num h) 5 := Within.outer.right.left
    have left : Within (.fst (.snd (.snd .outer))) env (num a) 6 := Within.outer.right.right.left
    have right : Within (.snd (.snd (.snd .outer))) env (num b) 6 := Within.outer.right.right.right
    have called := (run w).run self (Within.mk fuel (Within.mk right arg.left.right))
    have closure := Within.mk (Within.literal (y := treeJoin)) (Within.mk (Within.mk left arg.left.left) right)
    refine (Within.yes arg (Within.app closure called (tree_join_counted l (out w) ha hb))).mono ?_
    omega

def treeAfter : T :=
  let old := T.fst .outer
  let call := T.snd .outer
  let child := T.app predCode (.fst old)
  let a := T.fst (.snd old)
  let encoded := T.fst (.fst .arg)
  let tape := T.snd (.fst .arg)
  let tag := T.fst encoded
  let data := T.fst (.snd encoded)
  let quiet := walkPack (.literal .nil) tape
  let prime := walkPack (.mk (.literal (.tag 0)) a) tape
  let exhausted := walkPack (.mk (.literal (.tag 1)) a) tape
  let other := T.app (.app divCode a) data
  let split := T.app (.mk (.literal treeSecond) (.mk call (.mk child (.mk data other))))
    (.app call (.mk child (.mk data tape)))
  let base := T.fst data
  let exp := T.app predCode (.fst (.snd data))
  let compress := T.app (.mk (.literal treePowered) (.mk base exp))
    (.app call (.mk child (.mk base tape)))
  .branch .arg (.literal .nil)
    (.branch tag quiet
      (.branch (.snd tag) prime
        (.branch (.snd (.snd tag)) split
          (.branch (.snd (.snd (.snd tag))) compress exhausted))))

def treeWalk (node : T) : T :=
  let h := T.fst .arg
  let a := T.fst (.snd .arg)
  let w := T.snd (.snd .arg)
  let z := T.fst .outer
  let d := T.snd .outer
  let quiet := walkPack (.literal .nil) w
  let exhausted := walkPack (.mk (.literal (.tag 1)) a) w
  let same := T.app (.app eqCode a) (.literal (num 1))
  let next := T.app (.literal node) (.mk a (.mk z (.mk d w)))
  .branch same (.branch h exhausted (.app (.lam treeAfter) next)) quiet

def treeParams (z d : ℕ) : T := .pair (num z) (num d)

def treeFrame (node : T) (h a z d : ℕ) (w : List Bool) : T :=
  .pair (walkState h a w) (.pair (treeWalk node) (treeParams z d))

abbrev TreeKid := (b : ℕ) → 0<b → Input (SmallPart.Tree b)

def treeReply (kid : TreeKid) {a : ℕ} : Option (Outcome a × List Bool) → Option (SmallPart.Tree a × List Bool)
  | none => none
  | some (o,t) => SmallFactorStreamedWalk.afterInput kid o t

end BitYPrivate
