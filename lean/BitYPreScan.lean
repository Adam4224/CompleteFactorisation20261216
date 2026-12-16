module

public import BitYPreAdvance

@[expose] public section

/-! A reached stage scan makes one stage call per remaining candidate.
An absorbing factor or invalid result returns immediately. -/
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseStep (Pair)

def scanLeft : T := .fst .arg
def scanIndex : T := .fst (.snd .arg)
def scanPoint : T := .snd (.snd .arg)

def scanWork (step : T) : T :=
  .app (.app (.app (.app step (.fst .outer)) (.snd .outer)) scanIndex) scanPoint

def scanReturn : T :=
  let old := T.fst .outer
  let left := T.app predCode (.fst old)
  let index := T.app succCode (.fst (.snd old))
  let point := T.fst (.snd .arg)
  .branch (.fst .arg) (.app (.snd .outer) (.mk left (.mk index point))) .arg

def scanLoop (step : T) : T :=
  .branch scanLeft (.mk (.literal (.tag 0)) (.mk scanPoint (.literal .nil)))
    (.app (.lam scanReturn) (scanWork step))

def scanInput (left l : ℕ) (a : T) : T := .pair (num left) (.pair (num l) a)

def scanEnv (step : T) (n : ℕ) (f : T) (left l : ℕ) (a : T) : T :=
  .pair (scanInput left l a) (.pair (scanLoop step) (.pair (num n) f))

def scanRound (credit bound : ℕ) : ℕ := credit+30*bound.size+80

def StagePrice {n : ℕ} (step : T) (f : Dense (ZMod n)) (fTree : T) (valid : Pair n → Prop)
    (cap fee : ℕ) : Prop :=
  ∀ left l a aTree, 0<left → l+left≤cap → valid a → PairRel n a aTree →
    ∃ y, Within (scanWork step) (scanEnv step n fTree left l aTree) y fee ∧
      RResult (PairRel n) (BitCantorStageCursor.advance f l a) y

theorem pred_visit {A ρ : T} {a h : ℕ} (arg : Within A ρ (num a) h) :
    Within (.app predCode A) ρ (num (a-1)) (h+15*a.size+6) := by
  obtain ⟨i,le,ev⟩ := arg
  obtain ⟨c,hc,run⟩ := BitYArithmetic.pred_counted ev
  exact ⟨c,by omega,run⟩

theorem scan_counted {n cap fee left l : ℕ} {step fTree aTree : T} {f : Dense (ZMod n)} {a : Pair n}
    {valid : Pair n → Prop} (priced : StagePrice step f fTree valid cap fee)
    (closed : ∀ l a b, valid a → BitCantorStageCursor.advance f l a=.ok b → valid b)
    (limit : l+left≤cap) (ha : valid a) (ar : PairRel n a aTree) :
    ∃ y, Within (scanLoop step) (scanEnv step n fTree left l aTree) y
      (left*scanRound fee cap+12) ∧ RResult (PairRel n) (BitCantorStageCursor.scan f left l a) y := by
  induction left generalizing l a aTree with
  | zero =>
    let ζ := scanEnv step n fTree 0 l aTree
    have empty : Within scanLeft ζ .nil 3 := by
      have repr : Within scanLeft ζ (num 0) 3 := Within.arg.left
      rw [num_zero] at repr
      exact repr
    have pt : Within scanPoint ζ aTree 4 := Within.arg.right.right
    exact ⟨_,(Within.no empty (Within.mk Within.literal (Within.mk pt Within.literal))).mono
      (by simp only [Nat.zero_mul,Nat.zero_add]; decide),⟨rfl,ar,trivial⟩⟩
  | succ left ih =>
    let ζ := scanEnv step n fTree (left+1) l aTree
    have running : Within scanLeft ζ (num (left+1)) 3 := Within.arg.left
    obtain ⟨v,eval,spec⟩ := priced (left+1) l a aTree (Nat.succ_pos _) limit ha ar
    let back := T.pair v (.pair scanReturn ζ)
    have tag : Within (.fst .arg) back v.left 3 := Within.arg.fst
    rw [BitCantorStageCursor.scan]
    cases next : BitCantorStageCursor.advance f l a with
    | invalid =>
      rw [next] at spec
      have eq : v.left=.tag 2 := spec.1
      rw [eq] at tag
      refine ⟨v,?_,spec⟩
      refine (Within.positive running (Nat.succ_pos _) (Within.app Within.lam eval
        (Within.yes tag Within.arg))).mono ?_
      simp only [Nat.add_mul,Nat.one_mul,scanRound]
      omega
    | factor d =>
      rw [next] at spec
      have eq : v.left=.tag 1 := spec.1
      rw [eq] at tag
      refine ⟨v,?_,spec⟩
      refine (Within.positive running (Nat.succ_pos _) (Within.app Within.lam eval
        (Within.yes tag Within.arg))).mono ?_
      simp only [Nat.add_mul,Nat.one_mul,scanRound]
      omega
    | ok b =>
      rw [next] at spec
      have eq : v.left=.nil := spec.1
      rw [eq] at tag
      have cut : l+1+left≤cap := by omega
      obtain ⟨y,run,out⟩ := ih cut (closed l a b ha next) spec.2.1
      have oldLeft : Within (.fst (.fst .outer)) back (num (left+1)) 5 := Within.outer.left.left
      have oldIndex : Within (.fst (.snd (.fst .outer))) back (num l) 6 := Within.outer.left.right.left
      have pt : Within (.fst (.snd .arg)) back v.right.left 4 := Within.arg.snd.fst
      have counter := pred_visit oldLeft
      rw [Nat.add_sub_cancel] at counter
      have state := Within.mk counter (Within.mk (succ_apply oldIndex) pt)
      have self : Within (.snd .outer) back (.pair (scanLoop step) (.pair (num n) fTree)) 4 := Within.outer.right
      have resume := Within.app self state run
      have wi : l.size≤cap.size := Nat.size_le_size (by omega)
      have wl : (left+1).size≤cap.size := Nat.size_le_size (by omega)
      refine ⟨y,?_,out⟩
      refine (Within.positive running (Nat.succ_pos _) (Within.app Within.lam eval
        (Within.no tag resume))).mono ?_
      simp only [Nat.add_mul,Nat.one_mul,scanRound]
      omega

end BitYPre
