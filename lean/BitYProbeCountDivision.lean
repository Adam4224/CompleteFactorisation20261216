module

public import BitYProbeCountDivTerm

@[expose] public section

/-! A uniform tree code for exact dense monic division over all
nontrivial residue rings. It only descends on the post-cancellation
word, whose length is bounded by the original input length. -/
namespace BitYPre
open BitXCode BitYCost BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc trim lc_eq)
open BitCantorDenseDivision (divMod)
open BitCantorDenseDivision (divide)
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def quotientTerm : T :=
  let n := T.fst (.snd (.snd (.snd (.snd .outer))))
  let z := T.fst .outer
  .mk (.app (.app (.app denseAddCode n) z) (.fst .arg)) (.snd .arg)

def cancelTerm : T :=
  let n := T.fst (.snd (.snd .outer))
  let a := T.snd (.fst .outer)
  let b := T.snd (.snd (.snd .outer))
  let k := T.fst (.fst .outer)
  let next := nextCode n a b .arg
  .app (.lam quotientTerm) (.app (.snd .outer) (.mk (.app predCode k) next))

def divideLoop : T :=
  let n := T.fst .outer
  let b := T.snd .outer
  let a := T.snd .arg
  let done := T.mk (.literal .nil) a
  let le := T.app (.app leCode (denseInspection denseDegreeCode n b))
    (denseInspection denseDegreeCode n a)
  let cancel := T.app (.lam cancelTerm) (monomialCode n a b)
  .branch (.fst .arg) done
    (.branch (denseInspection denseZeroCode n a) (.branch le done cancel) done)

def divisionRound (n w : ℕ) :=
  3*divInspect n w + 38*w.size + monoPrice n w + nextPrice n w +
    w*denseUnitCost n + 15*(w+1).size + 440

def quotientCost (n w k : ℕ) := k*divisionRound n w+12

def divisionFrame {n : ℕ} (a b : Dense (ZMod n)) (fuel : ℕ) :=
  T.pair (.pair (num fuel) (denseTree a)) (.pair divideLoop (.pair (num n) (denseTree b)))

def pairDense {n : ℕ} (z : Dense (ZMod n) × Dense (ZMod n)) := T.pair (denseTree z.1) (denseTree z.2)

variable {n w k : ℕ} {a b : Dense (ZMod n)}

theorem quotient_count (pos : 0<n) (wa : a.length ≤ w) (wb : b.length ≤ w)
    (can : zero a = false ∧ degree b ≤ degree a) (big : 1<n) (mon : (poly b).Monic) (hk : k≤w)
    (prev : Within divideLoop (divisionFrame (cancelNext a b) b k)
      (pairDense (divide b k (cancelNext a b))) (quotientCost n w k)) :
    Within cancelTerm (.pair (denseTree (cancelWord a b)) (.pair cancelTerm (divisionFrame a b (k+1))))
      (pairDense (add (cancelWord a b) (divide b k (cancelNext a b)).1,
        (divide b k (cancelNext a b)).2))
      (quotientCost n w k+nextPrice n w+w*denseUnitCost n+15*(w+1).size+140) := by
  let z := cancelWord a b
  let q := divide b k (cancelNext a b)
  let env := T.pair (denseTree z) (.pair cancelTerm (divisionFrame a b (k+1)))
  let ctx := T.pair (pairDense q) (.pair quotientTerm env)
  have v : Within .arg env (denseTree z) 2 := .arg
  have src : Within .outer env (divisionFrame a b (k+1)) 3 := .outer
  have left : Within .arg ctx (pairDense q) 2 := .arg
  have frm : Within .outer ctx env 3 := .outer
  have zlen := (dense_cancel_bound big mon can wa).1
  have next := next_count pos src.right.right.left src.left.right src.right.right.right v wa wb zlen
  have pred : Within (.app predCode (.fst (.fst .outer))) env (num k) (5+15*(k+1).size+6) := by
    obtain ⟨_,l,r⟩ := src.left.left
    have h := BitYArithmetic.pred_counted r
    rw [Nat.add_sub_cancel] at h
    exact Within.mono h (by omega)
  have tail := Within.app src.right (pred.mk next) prev
  have addend := dense_add_counted pos frm.right.right.right.right.left frm.left left.left
  have sz := Nat.size_le_size (show k+1 ≤ w+1 by omega)
  have pw := Nat.mul_le_mul_right (denseUnitCost n) zlen
  exact (Within.app .lam tail (addend.mk left.right)).mono (by unfold z at *; omega)

theorem divide_count (big : 1<n) (wa : a.length ≤ w) (wb : b.length ≤ w)
    (mon : (poly b).Monic) (hk : k≤w+1) :
    Within divideLoop (divisionFrame a b k) (pairDense (divide b k a)) (quotientCost n w k) := by
  have pos : 0 < n := by omega
  induction k generalizing a with
  | zero =>
    rw [divide]
    unfold divisionFrame
    rw [num_zero]
    exact (Within.no Within.arg.left (Within.literal.mk Within.arg.right)).mono
      (by simp [quotientCost])
  | succ k ih =>
    rw [divide]
    let env := divisionFrame a b (k+1)
    have data : Within .arg env (.pair (num (k+1)) (denseTree a)) 2 := .arg
    have src : Within .outer env (.pair (num n) (denseTree b)) 3 := .outer
    have iszero := dense_zero_counted pos src.left data.right
    have da := dense_degree_counted pos src.left data.right
    have db := dense_degree_counted pos src.left src.right
    obtain ⟨_,ia,ea⟩ := da
    obtain ⟨_,ib,eb⟩ := db
    obtain ⟨_,ic,test⟩ := BitYArithmetic.le_counted eb ea
    have ca := lead_bound n wa
    have cb := lead_bound n wb
    have sz := Nat.size_le_size ((degree_length a).trans wa)
    have cost : quotientCost n w (k+1) = quotientCost n w k+divisionRound n w := by
      unfold quotientCost
      rw [Nat.succ_mul k]
      omega
    rw [cost]
    cases hzero : zero a with
    | true =>
      rw [hzero] at iszero
      rw [ite_eq_right (by simp)]
      exact (data.left.positive (Nat.succ_pos k)
        (Within.yes iszero (Within.literal.mk data.right))).mono (by unfold divisionRound; omega)
    | false =>
      rw [hzero] at iszero
      by_cases le : degree b ≤ degree a
      · have can := And.intro hzero le
        rw [ite_eq_left (And.intro (rfl : false=false) le)]
        rw [decide_eq_true le] at test
        have prev := ih (dense_cancel_bound big mon can wa).2 (by omega)
        have back := quotient_count pos wa wb can big mon (by omega) prev
        have term := mono_term_count pos src.left data.right src.right wa wb
        exact (data.left.positive (Nat.succ_pos k)
          (Within.no iszero (Within.yes (exact_cost test) (Within.app .lam term back)))).mono
          (by unfold divisionRound; omega)
      · rw [ite_eq_right (by simp [le])]
        rw [decide_eq_false le] at test
        exact (data.left.positive (Nat.succ_pos k)
          (Within.no iszero (Within.no (exact_cost test) (Within.literal.mk data.right)))).mono
          (by unfold divisionRound; omega)

def denseDivModBody : T :=
  let n := BitXCode.index 2
  let a := BitXCode.index 1
  let b := T.arg
  let monic := T.app (.app (.app zmodEqCode n) (denseInspection denseLcCode n b))
    (.literal (num 1))
  let fuel := T.app succCode (denseInspection denseDegreeCode n a)
  .branch monic (.mk (.literal .nil) a)
    (.app (.mk (.literal divideLoop) (.mk n b)) (.mk fuel a))

def denseDivModCode := T.lam (.lam (.lam denseDivModBody))

def denseDivModPrice (n w : ℕ) :=
  quotientCost n w (w+1)+2*divInspect n w+residueBasicCost n.size+15*w.size+120

theorem dense_divmod_counted {N A B ρ : T} {i j k : ℕ} (big : 1<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j)
    (hb : Within B ρ (denseTree b) k) (wa : a.length ≤ w) (wb : b.length ≤ w) :
    Within (.app (.app (.app denseDivModCode N) A) B) ρ
      (.pair (denseTree (divMod a b).1) (denseTree (divMod a b).2)) (i+j+k+denseDivModPrice n w) := by
  let env := T.pair (denseTree b) (.pair denseDivModBody
    (.pair (denseTree a) (.pair (.lam denseDivModBody)
      (.pair (num n) (.pair (.lam (.lam denseDivModBody)) ρ)))))
  have inN := exact_cost (BitYTrie.frame_counted 2 (num n) (ρ:=env) rfl)
  have inA := exact_cost (BitYTrie.frame_counted 1 (denseTree a) (ρ:=env) rfl)
  have inB : Within .arg env (denseTree b) 2 := .arg
  have pos : 0 < n := by omega
  have one : Within (.literal (num 1)) env (residue n 1) 1 := by
    let _ : Fact (1<n) := ⟨big⟩
    rw [residue_pos pos,ZMod.val_one]
    exact .literal
  have test := mod_eq_counted pos inN (dense_lc_counted pos inN inB) one
  have ca := lead_bound n wa
  have cb := lead_bound n wb
  unfold divMod
  by_cases mon : lc b=1
  · rw [ite_eq_left mon]
    rw [decide_eq_true mon] at test
    have deg := (degree_length a).trans wa
    have sz := Nat.size_le_size deg
    obtain ⟨_,l,r⟩ := dense_degree_counted pos inN inA
    have fuel := BitYArithmetic.succ_counted r
    have recur := divide_count (k:=degree a+1) big wa wb ((lc_eq b).symm.trans mon) (Nat.succ_le_succ deg)
    have le := Nat.mul_le_mul_right (divisionRound n w) (show degree a+1 ≤ w+1 by omega)
    exact (Within.app (Within.app (Within.app .lam hn .lam) ha .lam) hb
      (Within.yes test (Within.app (Within.literal.mk (inN.mk inB)) (Within.mk fuel inA) recur))).mono
      (by unfold denseDivModPrice quotientCost; omega)
  · rw [ite_eq_right mon]
    rw [decide_eq_false mon] at test
    exact (Within.app (Within.app (Within.app .lam hn .lam) ha .lam) hb
      (Within.no test (Within.literal.mk inA))).mono (by unfold denseDivModPrice; omega)

end BitYPre

set_option linter.hashCommand false in
#print axioms BitYPre.dense_divmod_counted
