module

public import BitYReconstructScan

@[expose] public section

/-! Three nested bounded scans retain the outer addresses in closures. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitYScalar (optionTree)
open BitPublicOrderClock (Run)
open BitPublicLiftClock (scanRun)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def scanTripleTest : T :=
  .app (.snd (.snd (.snd (.snd .outer)))) (.mk (.fst (.snd .outer)) (.mk (.fst .outer) .arg))

def scanTripleInner : T :=
  let cfg := T.snd .outer
  scanCode (.fst cfg) (.mk (.literal scanTripleTest) (.mk .arg .outer)) (natural 0) (.fst (.snd cfg))

def scanTripleOuter : T :=
  scanCode (.fst .outer) (.mk (.literal scanTripleInner) (.mk .arg .outer)) (natural 0) (.fst (.snd .outer))

def scanTriple (M C P : T) : T :=
  .app (.lam (scanCode (.fst .arg) (.mk (.literal scanTripleOuter) .arg) (natural 0) (.fst (.snd .arg))))
    (.mk M (.mk C P))

def tripleResult {X : Type} (A n : ℕ) (test : ℕ→ℕ→ℕ→Run (Option X)) :=
  scanRun A (fun i => scanRun A (fun j => scanRun A (test i j) 0 n) 0 n) 0 n

def tripleLeaf (F : ℕ) := F+25
def tripleInner (B F : ℕ) := scanWork B (tripleLeaf F)+30
def tripleOuter (B F : ℕ) := scanWork B (tripleInner B F)+30
def tripleWork (B F : ℕ) := scanWork B (tripleOuter B F)

theorem scan_positive {X : Type} (A : ℕ) (f : ℕ → Run (Option X)) (i n : ℕ) :
    0<(scanRun A f i n).2 := by
  cases n with
  | zero => exact Nat.zero_lt_succ A
  | succ n =>
    simp only [scanRun]
    split <;> omega

abbrev Triplet {X : Type} (enc : X → T) (test : ℕ→ℕ→ℕ→Run (Option X)) (p : T) (n B F : ℕ) :=
  ∀ a y b, a<n → y<n → b<n → (test a y b).2.size≤B →
    Call p (.pair (num a) (.pair (num y) (num b))) (runTree (optionTree enc) (test a y b)) (F*(test a y b).2)

theorem scan_inner_call {X : Type} {A n B F a y : ℕ} {p : T}
    (enc : X → T) (test : ℕ→ℕ→ℕ→Run (Option X))
    (width : n.size≤B) (fit : (scanRun A (test a y) 0 n).2.size≤B)
    (positive : ∀ a y b,0<(test a y b).2) (h : Triplet enc test p n B F)
    (ha : a<n) (hy : y<n) :
    Call (.pair scanTripleInner (.pair (num a) (.pair (num A) (.pair (num n) p)))) (num y)
      (runTree (optionTree enc) (scanRun A (test a y) 0 n))
      (tripleInner B F*(scanRun A (test a y) 0 n).2) := by
  let cfg := T.pair (num A) (.pair (num n) p)
  let env := push (num y) scanTripleInner (.pair (num a) cfg)
  let cap := T.pair (num y) (.pair (num a) cfg)
  have trial : Trial B (tripleLeaf F) enc (test a y) (.pair scanTripleTest cap) 0 (0+n) := by
    intro b _ hb fee
    let source := push (num b) scanTripleTest cap
    have f' : Within (.snd (.snd (.snd (.snd .outer)))) source p 7 := Within.outer.right.right.right.right
    have a' : Within (.fst (.snd .outer)) source (num a) 5 := Within.outer.right.left
    have y' : Within (.fst .outer) source (num y) 4 := Within.outer.left
    have b' : Within .arg source (num b) 2 := Within.arg
    have exec := (h a y b ha hy (by simpa only [Nat.zero_add] using hb) fee).run f'
      (Within.mk a' (Within.mk y' b'))
    have paid := Nat.le_mul_of_pos_right 25 (positive a y b)
    refine .body (exec.mono ?_)
    change _≤(F+25)*(test a y b).2
    rw [Nat.add_mul]
    omega
  have av : Within (.fst (.snd .outer)) env (num A) 5 := Within.outer.right.left
  have dv : Within (.fst (.snd (.snd .outer))) env (num n) 6 := Within.outer.right.right.left
  have cb : Within (.mk (.literal scanTripleTest) (.mk .arg .outer)) env (.pair scanTripleTest cap) 8 :=
    Within.mk Within.literal (Within.mk Within.arg Within.outer)
  have run := scan_counted enc (test a y) av cb (Within.literal (y:=num 0)) dv
    (by simpa only [Nat.zero_add] using width) fit trial
  have room := Nat.le_mul_of_pos_right 30 (scan_positive A (test a y) 0 n)
  refine .body (run.mono ?_)
  change _≤(scanWork B (tripleLeaf F)+30)*(scanRun A (test a y) 0 n).2
  rw [Nat.add_mul]
  omega

theorem scan_triple_counted {X : Type} {M C P p ρ : T} {A n B F i j k : ℕ}
    (enc : X → T) (test : ℕ→ℕ→ℕ→Run (Option X))
    (m : Within M ρ (num A) i) (ct : Within C ρ (num n) j) (prog : Within P ρ p k)
    (width : n.size≤B) (fit : (tripleResult A n test).2.size≤B)
    (positive : ∀ a y b,0<(test a y b).2) (h : Triplet enc test p n B F) :
    Within (scanTriple M C P) ρ (runTree (optionTree enc) (tripleResult A n test))
      (i+j+k+tripleWork B F*(tripleResult A n test).2+23) := by
  let cfg := T.pair (num A) (.pair (num n) p)
  let mid a := fun y => scanRun A (test a y) 0 n
  let top a := scanRun A (mid a) 0 n
  have outer (a : ℕ) (ha : a<n) (fit' : (top a).2.size≤B) :
      Call (.pair scanTripleOuter cfg) (num a) (runTree (optionTree enc) (top a))
        (tripleOuter B F*(top a).2) := by
    let env := push (num a) scanTripleOuter cfg
    have av : Within (.fst .outer) env (num A) 4 := Within.outer.left
    have ct' : Within (.fst (.snd .outer)) env (num n) 5 := Within.outer.right.left
    have cb : Within (.mk (.literal scanTripleInner) (.mk .arg .outer)) env
        (.pair scanTripleInner (.pair (num a) cfg)) 8 := Within.mk Within.literal (Within.mk Within.arg Within.outer)
    have work := scan_counted enc (mid a) av cb (Within.literal (y:=num 0)) ct'
      (by simpa only [Nat.zero_add] using width) fit'
      (fun y _ hy fee => scan_inner_call enc test width fee positive h ha (by simpa only [Nat.zero_add] using hy))
    change Within _ _ _ (4+8+1+5+scanWork B (tripleInner B F)*(top a).2+5) at work
    have room := Nat.le_mul_of_pos_right 30 (scan_positive A (mid a) 0 n)
    refine .body (work.mono ?_)
    change _≤(scanWork B (tripleInner B F)+30)*(top a).2
    rw [Nat.add_mul]
    change 30≤30*(top a).2 at room
    omega
  let body := scanCode (.fst .arg) (.mk (.literal scanTripleOuter) .arg) (natural 0) (.fst (.snd .arg))
  let env := push cfg body ρ
  have a : Within (.fst .arg) env (num A) 3 := Within.arg.left
  have count' : Within (.fst (.snd .arg)) env (num n) 4 := Within.arg.right.left
  have cb : Within (.mk (.literal scanTripleOuter) .arg) env (.pair scanTripleOuter cfg) 4 :=
    Within.mk Within.literal Within.arg
  have call : Trial B (tripleOuter B F) enc top (.pair scanTripleOuter cfg) 0 (0+n) := by
    intro a _ ha paid
    exact outer a (by simpa only [Nat.zero_add] using ha) paid
  have work := scan_counted enc top a cb (Within.literal (y:=num 0)) count'
    (by simpa only [Nat.zero_add] using width) fit call
  change Within _ _ _ (3+4+1+4+tripleWork B F*(tripleResult A n test).2+5) at work
  exact (Within.app Within.lam (Within.mk m (Within.mk ct prog)) work).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.scan_triple_counted
