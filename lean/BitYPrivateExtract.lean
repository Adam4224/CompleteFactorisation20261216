module

public import BitYPrivateFactorList

@[expose] public section

/-! The exact extraction pass over a guarded split tree. At a split it
evaluates each child once, and both branches of the report are reused. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Tree extract)
open BitYArithmetic (powCost)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def reportPair {a : ℕ} (y : ℕ) (t : Tree a) : T :=
  .pair (factorsTree (extract y t).1) (num (extract y t).2)

def extractSplit : T :=
  let r := T.arg
  let l := T.outer
  let closure := T.mk (.literal appendFactors) (.fst r)
  .mk (.app closure (.fst l)) (.app (.app mulCode (.snd l)) (.snd r))

def extractRight : T :=
  let old := T.outer
  let r := T.snd (.snd (.snd (.fst old)))
  .app (.mk (.literal extractSplit) .arg) (.app (.snd old) r)

def extractPower : T :=
  let e := T.app succCode (.snd (.snd (.fst .outer)))
  let closure := T.mk (.literal raiseFactors) e
  .mk (.app closure (.fst .arg)) (.app (.app powCode (.snd .arg)) e)

def extractBody : T :=
  let tag := T.fst .arg
  let value := T.snd .arg
  let left := T.snd (.fst value)
  let empty := T.literal .nil
  let one := T.literal (num 1)
  let none := T.mk empty value
  let unit := T.mk empty one
  let seen := T.mk (.mk (.mk value one) empty) one
  let prime := T.branch (.app (.app leCode value) .outer) none seen
  let r := T.app (.snd .env) left
  .branch .arg unit (.branch tag prime
    (.branch (.snd tag) none (.branch (.snd (.snd tag))
      (.app (.lam extractRight) r) (.app (.lam extractPower) r))))

def extractFrame {a : ℕ} (y : ℕ) (t : Tree a) : T :=
  .pair (smallTree t) (.pair extractBody (num y))

def extractPrice (y : ℕ) : {a : ℕ} → Tree a → ℕ
  | _, .one => 10
  | _, .prime p _ => 38*min p.size y.size+70
  | _, .exhausted _ _ => 25
  | _, .split _ _ l r => extractPrice y l+extractPrice y r+
    14*(extract y l).1.length+(extract y l).2.size*(64*(extract y r).2.size+60)+125
  | _, .power t k => extractPrice y t+30*k.size+factorWidth (k+1).size (extract y t).1+
    powCost (extract y t).2 (k+1)+100

private theorem extract_split {a b : ℕ} (y : ℕ) (l : Tree a) (r : Tree b) (ha : 2≤a) (hb : 2≤b) :
    Within extractSplit (.pair (reportPair y r) (.pair extractSplit (reportPair y l)))
      (reportPair y (.split ha hb l r))
      (14*(extract y l).1.length+(extract y l).2.size*(64*(extract y r).2.size+60)+60) := by
  let ρ := T.pair (reportPair y r) (.pair extractSplit (reportPair y l))
  have factorsL : Within (.fst .outer) ρ (factorsTree (extract y l).1) 4 := Within.outer.left
  have remainL : Within (.snd .outer) ρ (num (extract y l).2) 4 := Within.outer.right
  have factorsR : Within (.fst .arg) ρ (factorsTree (extract y r).1) 3 := Within.arg.left
  have remainR : Within (.snd .arg) ρ (num (extract y r).2) 3 := Within.arg.right
  have append := Within.app (Within.mk (Within.literal (y := appendFactors)) factorsR) factorsL
    (append_factors_counted (extract y l).1 (extract y r).1)
  refine (Within.mk append (mul_apply remainL remainR)).mono ?_
  omega

private theorem extract_right {a b : ℕ} (y : ℕ) (l : Tree a) (r : Tree b) (ha : 2≤a) (hb : 2≤b)
    (call : Within extractBody (extractFrame y r) (reportPair y r) (extractPrice y r)) :
    Within extractRight (.pair (reportPair y l) (.pair extractRight (extractFrame y (.split ha hb l r))))
      (reportPair y (.split ha hb l r))
      (extractPrice y r+14*(extract y l).1.length+(extract y l).2.size*(64*(extract y r).2.size+60)+85) := by
  let env := T.pair (reportPair y l) (.pair extractRight (extractFrame y (.split ha hb l r)))
  have cl : Within (.snd .outer) env (.pair extractBody (num y)) 4 := Within.outer.right
  have data : Within (.snd (.snd (.snd (.fst .outer)))) env (smallTree r) 7 :=
    Within.outer.left.right.right.right
  refine (Within.app (Within.mk (Within.literal (y := extractSplit)) Within.arg)
    (Within.app cl data call) (extract_split y l r ha hb)).mono ?_
  omega

private theorem extract_power {a : ℕ} (y : ℕ) (t : Tree a) (k : ℕ) :
    Within extractPower (.pair (reportPair y t) (.pair extractPower (extractFrame y (.power t k))))
      (reportPair y (.power t k)) (30*k.size+factorWidth (k+1).size (extract y t).1+
        powCost (extract y t).2 (k+1)+65) := by
  let env := T.pair (reportPair y t) (.pair extractPower (extractFrame y (.power t k)))
  have idx : Within (.snd (.snd (.fst .outer))) env (num k) 6 := Within.outer.left.right.right
  have l : Within (.fst .arg) env (factorsTree (extract y t).1) 3 := Within.arg.left
  have r : Within (.snd .arg) env (num (extract y t).2) 3 := Within.arg.right
  have e := succ_apply idx
  have up := Within.app (Within.mk (Within.literal (y := raiseFactors)) e) l
    (raise_factors_counted (k+1) (extract y t).1)
  refine (Within.mk up (pow_apply r e)).mono ?_
  omega

theorem extract_counted (y : ℕ) {a : ℕ} (t : Tree a) :
    Within extractBody (extractFrame y t) (reportPair y t) (extractPrice y t) := by
  induction t with
  | one => exact (Within.no Within.arg (Within.mk Within.literal Within.literal)).mono (by change 6≤10; decide)
  | prime p cert =>
    let ρ := extractFrame y (.prime p cert)
    have arg : Within .arg ρ (smallTree (.prime p cert)) 2 := Within.arg
    have q : Within (.snd .arg) ρ (num p) 3 := arg.right
    have ctx : Within .outer ρ (num y) 3 := Within.outer
    have run := le_apply q ctx
    by_cases take : p≤y
    · rw [decide_eq_true take] at run
      simp only [reportPair,extract,ite_eq_left take]
      refine (Within.yes arg (Within.no arg.left (Within.yes run
        (Within.mk (Within.mk (Within.mk q Within.literal) Within.literal) Within.literal)))).mono ?_
      rw [extractPrice]
      omega
    · rw [decide_eq_false take] at run
      simp only [reportPair,extract,ite_eq_right take]
      refine (Within.yes arg (Within.no arg.left (Within.no run (Within.mk Within.literal q)))).mono ?_
      rw [extractPrice]
      omega
  | exhausted a ha =>
    let ρ := extractFrame y (.exhausted a ha)
    have arg : Within .arg ρ (smallTree (.exhausted a ha)) 2 := Within.arg
    exact (Within.yes arg (Within.yes arg.left (Within.no arg.left.right
      (Within.mk Within.literal arg.right)))).mono (by change 17≤25; decide)
  | @split a b ha hb l r il ir =>
    let ρ := extractFrame y (.split ha hb l r)
    have arg : Within .arg ρ (smallTree (.split ha hb l r)) 2 := Within.arg
    have fn : Within (.snd .env) ρ (.pair extractBody (num y)) 2 := Within.env.right
    have child : Within (.snd (.fst (.snd .arg))) ρ (smallTree l) 5 := arg.right.left.right
    have visit := Within.app fn child il
    refine (Within.yes arg (Within.yes arg.left (Within.yes arg.left.right (Within.no arg.left.right.right
      (Within.app Within.lam visit (extract_right y l r ha hb ir)))))).mono ?_
    rw [extractPrice]
    omega
  | @power a t k ih =>
    let ρ := extractFrame y (.power t k)
    have arg : Within .arg ρ (smallTree (.power t k)) 2 := Within.arg
    have fn : Within (.snd .env) ρ (.pair extractBody (num y)) 2 := Within.env.right
    have child : Within (.snd (.fst (.snd .arg))) ρ (smallTree t) 5 := arg.right.left.right
    have visit := Within.app fn child ih
    refine (Within.yes arg (Within.yes arg.left (Within.yes arg.left.right (Within.yes arg.left.right.right
      (Within.app Within.lam visit (extract_power y t k)))))).mono ?_
    rw [extractPrice]
    omega

end BitYPrivate
