module

public import BitYPrivateTreeRun
public import BitAuxiliaryPaidReport
import all BitCantorPaidTreeBound

@[expose] public section

/-! Walk receipts carry their exact debit even on a short read. The left
receipt is retained while evaluating the right cofactor on its suffix. -/
noncomputable section
namespace BitYFlagPaid
open BitXCode BitYCost BitYPre BitYPrivate
open BitCantorPaidTree (Receipt Kids after consume walk atNode)
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open private split_room power_room positive node_mono after_bound from BitCantorPaidTreeBound
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option autoImplicit false


abbrev Result (a : ℕ) := Receipt (SmallPart.Tree a)
def encode {a : ℕ} (r : Result a) := T.pair (num r.paid) (treeTape r.out)

def appendPay : T :=
  .mk (.app (.app addCode (.fst .outer)) (.fst .arg))
    (.app (.mk (.literal treeJoin) (.snd .outer)) (.snd .arg))

def secondPay : T :=
  let call := T.fst .outer
  let h := T.fst (.snd .outer)
  let left := T.fst (.snd (.snd .outer))
  let right := T.snd (.snd (.snd .outer))
  let result := T.fst (.snd .arg)
  let closure := T.mk (.literal appendPay) (.mk (.fst .arg) (.mk (.mk left (.fst result)) right))
  let next := T.app call (.mk h (.mk right (.snd result)))
  .branch (.snd .arg) .arg (.app closure next)

def powerPay : T :=
  .mk (.fst .arg) (.app (.mk (.literal treePowered) .outer) (.snd .arg))

theorem charge_power {a : ℕ} (j : ℕ) (r : Result a) :
    Within powerPay (.pair (encode r) (.pair powerPay (.pair (num a) (num j))))
      (.pair (num r.paid) (treeTape (r.out.map fun (t,w) => (SmallPart.Tree.power t j,w)))) 70 := by
  exact (Within.mk Within.arg.left (Within.app (Within.mk Within.literal Within.outer)
    Within.arg.right (tree_power_counted j r.out))).mono (by decide)

theorem charge_join {a b n : ℕ} (l : SmallPart.Tree a) (r : Result b) (ha : 2≤a) (hb : 2≤b) :
    Within appendPay (.pair (encode r) (.pair appendPay
      (.pair (num n) (.pair (.pair (num a) (smallTree l)) (num b)))))
      (.pair (num (n+r.paid)) (treeTape (r.out.map fun (u,t) => (SmallPart.Tree.split ha hb l u,t))))
      (15*n.size+64*r.paid.size+120) := by
  let env := T.pair (encode r) (.pair appendPay
    (.pair (num n) (.pair (.pair (num a) (smallTree l)) (num b))))
  have add := add_apply (show Within (.fst .outer) env (num n) 4 from Within.outer.left)
    (show Within (.fst .arg) env (num r.paid) 3 from Within.arg.left)
  exact (Within.mk add (Within.app (Within.mk Within.literal Within.outer.right)
    Within.arg.right (tree_join_counted l r.out ha hb))).mono (by omega)

def combine {a b : ℕ} (ha : 2≤a) (hb : 2≤b) (first : Result a) (right : List Bool → Result b) :=
  consume first fun l w => BitCantorPaidTree.map (right w) (SmallPart.Tree.split ha hb l)

theorem charge_second {call : T} {h a b : ℕ} {out : List Bool → Result b} {price W : ℕ}
    (run : ∀ w, Call call (walkState h b w) (encode (out w)) price)
    (ha : 2≤a) (hb : 2≤b) (first : Result a)
    (wl : first.paid.size≤W) (wr : ∀ w, (out w).paid.size≤W) :
    Within secondPay (.pair (encode first)
      (.pair secondPay (.pair call (.pair (num h) (.pair (num a) (num b))))))
      (encode (combine ha hb first out)) (price+79*W+220) := by
  rcases first with ⟨paid,_|⟨l,w⟩⟩
  · exact (Within.no Within.arg.right Within.arg).mono (by omega)
  let env := T.pair (T.pair (num paid) (treeTape (some (l,w))))
    (.pair secondPay (.pair call (.pair (num h) (.pair (num a) (num b)))))
  have arg : Within (.snd .arg) env (treeTape (some (l,w))) 3 := Within.arg.right
  have self : Within (.fst .outer) env call 4 := Within.outer.left
  have fuel : Within (.fst (.snd .outer)) env (num h) 5 := Within.outer.right.left
  have left : Within (.fst (.snd (.snd .outer))) env (num a) 6 := Within.outer.right.right.left
  have right : Within (.snd (.snd (.snd .outer))) env (num b) 6 := Within.outer.right.right.right
  have called := (run w).run self (Within.mk fuel (Within.mk right arg.left.right))
  have closure := Within.mk (Within.literal (y := appendPay))
    (Within.mk (Within.arg.left) (Within.mk (Within.mk left arg.left.left) right))
  have eq : encode (combine ha hb ⟨paid,some (l,w)⟩ out) =
      .pair (num (paid+(out w).paid)) (treeTape ((out w).out.map fun (u,t) =>
        (SmallPart.Tree.split ha hb l u,t))) := by
    unfold combine BitCantorPaidTree.map consume encode
    dsimp only
    cases (out w).out with
    | none => rfl
    | some x => cases x; rfl
  rw [eq]
  refine (Within.yes arg (Within.app closure called (charge_join l (out w) ha hb))).mono ?_
  change paid.size≤W at wl
  have := wr w
  omega

end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.charge_second
