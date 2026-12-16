module

public import BitYPrivateFactorList
public import FastEllipticMergedReport
public import BitYPreScan

@[expose] public section

/-! Pack the extracted factors into the same certified tree used by the
native gate. The product index is carried with each packed subtree. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Tree Factors value verified)
open BitYArithmetic (powCost)
open FastEllipticMergedReport (join pack)

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

def indexedTree {a : ℕ} (t : Tree a) : T := .pair (num a) (smallTree t)

def joinIndexed : T :=
  let left := T.arg
  let right := T.outer
  let test := fun t => T.app (.app eqCode (.fst t)) (.literal (num 1))
  .branch (test left) (.branch (test right)
    (joinChildren (.fst left) (.snd left) (.fst right) (.snd right)) (.snd left)) (.snd right)

theorem join_indexed_counted {a b : ℕ} (l : Tree a) (r : Tree b) :
    Within joinIndexed (.pair (indexedTree l) (.pair joinIndexed (indexedTree r)))
      (smallTree (join l r)) 420 := by
  let env := T.pair (indexedTree l) (.pair joinIndexed (indexedTree r))
  have left : Within .arg env (indexedTree l) 2 := Within.arg
  have right : Within .outer env (indexedTree r) 3 := Within.outer
  have aRep : Within (.fst .arg) env (num a) 3 := left.left
  have bRep : Within (.fst .outer) env (num b) 4 := right.left
  have t := eq_apply aRep (Within.literal (y := num 1))
  have u := eq_apply bRep (Within.literal (y := num 1))
  have aw : min a.size (1:ℕ).size≤1 := min_le_right _ _
  have bw : min b.size (1:ℕ).size≤1 := min_le_right _ _
  by_cases ha : a=1
  · rw [decide_eq_true ha] at t
    unfold join
    rw [dite_eq_left ha,smallTree_cast]
    refine (Within.yes t right.right).mono ?_
    omega
  · rw [decide_eq_false ha] at t
    unfold join
    rw [dite_eq_right ha]
    by_cases hb : b=1
    · rw [decide_eq_true hb] at u
      rw [dite_eq_left hb,smallTree_cast]
      refine (Within.no t (Within.yes u left.right)).mono ?_
      omega
    · rw [decide_eq_false hb] at u
      rw [dite_eq_right hb]
      refine (Within.no t (Within.no u
        (Within.mk Within.literal (Within.mk (Within.mk aRep left.right) (Within.mk bRep right.right))))).mono ?_
      omega

def packJoin : T :=
  let r := T.fst .outer
  let prod := T.app (.app mulCode (.fst .arg)) (.fst r)
  let t := T.app (.mk (.literal joinIndexed) r) .arg
  .mk prod t

def packCons : T :=
  let pe := T.fst (.fst .outer)
  let p := T.fst pe
  let e := T.snd pe
  let node := powerChild p (.mk (.literal (.tag 0)) p) (.app predCode e)
  .app (.lam packJoin) (.mk (.app (.app powCode p) e) node)

def packBody : T :=
  .branch .arg (.literal (indexedTree Tree.one))
    (.app (.lam packCons) (.app (.snd .env) (.snd .arg)))

def packPrice : Factors → ℕ
  | [] => 5
  | p::ts => packPrice ts + powCost p.1 p.2 + 15*p.2.size +
    (p.1^p.2).size*(64*(value ts).size+60)+620

private theorem pack_join_counted {a b : ℕ} (l : Tree a) (r : Tree b) (old : T) :
    Within packJoin (.pair (indexedTree l) (.pair packJoin (.pair (indexedTree r) old)))
      (indexedTree (join l r)) (a.size*(64*b.size+60)+470) := by
  let env := T.pair (indexedTree l) (.pair packJoin (.pair (indexedTree r) old))
  have left : Within .arg env (indexedTree l) 2 := Within.arg
  have right : Within (.fst .outer) env (indexedTree r) 4 := Within.outer.left
  have product := mul_apply left.left right.left
  have joined := Within.app (Within.mk (Within.literal (y := joinIndexed)) right) left (join_indexed_counted l r)
  refine (Within.mk product joined).mono ?_
  omega

theorem pack_counted (y : ℕ) (xs : Factors) (verified : verified y xs) (ρ : T) :
    Within packBody (.pair (factorsTree xs) (.pair packBody ρ)) (indexedTree (pack y xs verified)) (packPrice xs) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by decide)
  | cons p ts ih =>
    obtain ⟨p,e⟩ := p
    have prime := (verified (p,e) (List.mem_cons_self ..)).1
    have exp := (verified (p,e) (List.mem_cons_self ..)).2.2
    let rest : SmallPart.verified y ts := fun pe hz => verified pe (List.mem_cons_of_mem _ hz)
    cases e with
    | zero => simp only at exp; omega
    | succ e =>
      let base := T.pair (factorsTree ((p,e+1)::ts)) (.pair packBody ρ)
      let env := T.pair (indexedTree (pack y ts rest)) (.pair packCons base)
      let head := Tree.power (Tree.prime p prime) e
      have a : Within (.fst (.fst (.fst .outer))) env (num p) 6 := Within.outer.left.left.left
      have b : Within (.snd (.fst (.fst .outer))) env (num (e+1)) 6 := Within.outer.left.left.right
      have pred := pred_visit b
      rw [Nat.add_sub_cancel] at pred
      have node := Within.mk (Within.literal (y := .tag 3))
        (Within.mk (Within.mk a (Within.mk (Within.literal (y := .tag 0)) a)) pred)
      have headRep := Within.mk (pow_apply a b) node
      have packHead := Within.app Within.lam headRep (pack_join_counted head (pack y ts rest) (.pair packCons base))
      have arg : Within .arg base (factorsTree ((p,e+1)::ts)) 2 := Within.arg
      have fn : Within (.snd .env) base (.pair packBody ρ) 2 := Within.env.right
      have tail := Within.app fn arg.right (ih rest)
      refine (Within.yes arg (Within.app Within.lam tail packHead)).mono ?_
      simp only [packPrice,Prod.fst,Prod.snd]
      omega

end BitYPrivate
