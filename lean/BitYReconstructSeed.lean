module

public import BitYReconstructCheckSeed
public import BitYReconstructBranchSeed
public import BitYReconstructCompare
public import BitYScalarCompare

@[expose] public section

/-! A single seed attempt evaluates the check once. On its successful
branch it computes the lift, the square and the exact comparison. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run multiplyRun)
open BitPublicLiftClock (checkRun branchRun seedRun compareTicks)
open BitYScalar (optionTree)

set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

def seedArgs (M L P I W Y B : T) : T := .mk M (.mk L (.mk P (.mk I (.mk W (.mk Y B)))))

def seedSetup (A : ℕ) (low target : Word) (t : ℕ) (w y b : Word) : T :=
  .pair (num A) (.pair (wordTree low) (.pair (wordTree target)
    (.pair (num t) (.pair (wordTree w) (.pair (wordTree y) (wordTree b))))))

def seedCharge : T :=
  let packet := register 4
  let hit := T.fst (register 0)
  let value := T.fst (register 2)
  let opt := T.branch hit (.literal .nil) (.mk value (.literal .nil))
  .mk opt (sumCode [.snd (register 3),.snd (register 2),.snd (register 1),.snd (register 0),suc (.fst packet)])

def seedCompare : T :=
  let packet := register 3
  .app (.lam seedCharge)
    (compareWord (.fst packet) (.fst .arg) (.fst (.snd (.snd packet))))

def seedSquare : T :=
  let packet := register 2
  .app (.lam seedCompare)
    (multiplyCode (.fst packet) (.fst (.snd packet)) (.fst .arg) (.fst .arg))

def seedSelect : T :=
  let packet := T.fst .outer
  let A := T.fst packet
  let low := T.fst (.snd packet)
  let target := T.fst (.snd (.snd packet))
  let count := T.fst (.snd (.snd (.snd packet)))
  let w := T.fst (.snd (.snd (.snd (.snd packet))))
  let yb := T.snd (.snd (.snd (.snd (.snd packet))))
  let none := T.mk (.literal .nil) (plus (.snd .arg) (suc A))
  let go := branchRunCode A low target count w (.mk (signed 2) yb)
  .branch (.fst .arg) none (.app (.lam seedSquare) go)

def seedLoop : T :=
  let packet := T.arg
  let A := T.fst packet
  let low := T.fst (.snd packet)
  let target := T.fst (.snd (.snd packet))
  let w := T.fst (.snd (.snd (.snd (.snd packet))))
  let yb := T.snd (.snd (.snd (.snd (.snd packet))))
  .app (.lam seedSelect) (checkRunCode A low target w (.fst yb) (.snd yb))

def seedCode (M L P I W Y B : T) : T := .app (.lam seedLoop) (seedArgs M L P I W Y B)

def seedCore (B : ℕ) := branchRunWork B+checkRunWork B+multiplyWork B+wordWork B
def seedWork (B : ℕ) := seedCore B+1000*B+1000

theorem seed_body (A B : ℕ) (low target : Word) (t : ℕ) (w y b : Word) (ρ : T)
    (fit : (seedRun A low target t w y b).2.size≤B) :
    Within seedLoop (push (seedSetup A low target t w y b) seedLoop ρ)
      (runTree (optionTree wordTree) (seedRun A low target t w y b))
      (seedWork B*(seedRun A low target t w y b).2) := by
  let e := push (seedSetup A low target t w y b) seedLoop ρ
  let good := checkRun A low target w y b
  let f := seedCore B
  let R := seedWork B
  have tick : A+1≤(seedRun A low target t w y b).2 := by
    simp only [seedRun]
    split <;> omega
  have msize := (Nat.size_le_size ((Nat.le_succ A).trans tick)).trans fit
  have chk : good.2≤(seedRun A low target t w y b).2 := by
    simp only [seedRun,show checkRun A low target w y b=good from rfl]
    split <;> omega
  have fitCheck := (Nat.size_le_size chk).trans fit
  have H : Within (.fst .arg) e (num A) 3 := Within.arg.left
  have L : Within (.fst (.snd .arg)) e (wordTree low) 4 := Within.arg.right.left
  have P : Within (.fst (.snd (.snd .arg))) e (wordTree target) 5 := Within.arg.right.right.left
  have W : Within (.fst (.snd (.snd (.snd (.snd .arg))))) e (wordTree w) 7 :=
    Within.arg.right.right.right.right.left
  have Y : Within (.fst (.snd (.snd (.snd (.snd (.snd .arg)))))) e (wordTree y) 8 :=
    Within.arg.right.right.right.right.right.left
  have U : Within (.snd (.snd (.snd (.snd (.snd (.snd .arg)))))) e (wordTree b) 8 :=
    Within.arg.right.right.right.right.right.right
  have check := check_run_counted H L P W Y U fitCheck
  change Within _ _ (runTree T.bit good) (3+4+5+7+8+8+checkRunWork B*good.2+7) at check
  let e1 := push (runTree T.bit good) seedSelect e
  have a : Within (.fst (.fst .outer)) e1 (num A) 5 := Within.outer.left.left
  have v : Within (.snd .arg) e1 (num good.2) 3 := Within.arg.right
  have test : Within (.fst .arg) e1 (.bit good.1) 3 := Within.arg.left
  have coreCheck : checkRunWork B*good.2≤f*good.2 :=
    Nat.mul_le_mul_right _ (by unfold f seedCore; omega)
  have rem : 1000*B+1000≤R*(A+1) :=
    (show 1000*B+1000≤R by unfold R seedWork; omega).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ A))
  cases yes : good.1 with
  | false =>
    have sub : (good.2+(A+1)).size≤B := by
      simpa only [seedRun,show checkRun A low target w y b=good from rfl,yes,Bool.false_eq_true,ite_false] using fit
    have base := plus_small v (suc_small a msize) fitCheck
      ((Nat.size_le_size (Nat.le_add_left (A+1) good.2)).trans sub)
    rw [yes] at test
    have pass := Within.no (b:=.app (.lam seedSquare)
      (branchRunCode (.fst (.fst .outer)) (.fst (.snd (.fst .outer))) (.fst (.snd (.snd (.fst .outer))))
        (.fst (.snd (.snd (.snd (.fst .outer))))) (.fst (.snd (.snd (.snd (.snd (.fst .outer))))))
        (.mk (signed 2) (.snd (.snd (.snd (.snd (.snd (.fst .outer))))))))) test
      (Within.mk (Within.literal (y:=.nil)) base)
    have h := Within.app Within.lam check pass
    have same : seedRun A low target t w y b=(none,good.2+(A+1)) := by simp only [seedRun,show checkRun A low target w y b=good from rfl,yes]; rfl
    rw [same]
    apply h.mono
    change _≤R*(good.2+(A+1))
    have core : f*good.2≤R*good.2 := Nat.mul_le_mul_right _ (by unfold R seedWork f; omega)
    rw [Nat.mul_add]
    omega
  | true =>
    let cand := branchRun A low target t w y b
    let squared := multiplyRun A low cand.1 cand.1
    let cmp := compareTicks A squared.1 target
    let S := good.2+cand.2+squared.2+cmp+(A+1)
    have exactResult : seedRun A low target t w y b=
        (if squared.1=target then some cand.1 else none,S) := by
      simp only [seedRun,show checkRun A low target w y b=good from rfl,yes]
      rfl
    have bound : S.size≤B := by rw [exactResult] at fit; exact fit
    have sz {d : ℕ} (le : d≤good.2+cand.2+squared.2+cmp+(A+1)) : d.size≤B :=
      (Nat.size_le_size le).trans bound
    have l : Within (.fst (.snd (.fst .outer))) e1 (wordTree low) 6 := Within.outer.left.right.left
    have p : Within (.fst (.snd (.snd (.fst .outer)))) e1 (wordTree target) 7 := Within.outer.left.right.right.left
    have count : Within (.fst (.snd (.snd (.snd (.fst .outer))))) e1 (num t) 8 :=
      Within.outer.left.right.right.right.left
    have w' : Within (.fst (.snd (.snd (.snd (.snd (.fst .outer)))))) e1 (wordTree w) 9 :=
      Within.outer.left.right.right.right.right.left
    have y' : Within (.fst (.snd (.snd (.snd (.snd (.snd (.fst .outer))))))) e1 (wordTree y) 10 :=
      Within.outer.left.right.right.right.right.right.left
    have b' : Within (.snd (.snd (.snd (.snd (.snd (.snd (.fst .outer))))))) e1 (wordTree b) 10 :=
      Within.outer.left.right.right.right.right.right.right
    have pair : Within (.snd (.snd (.snd (.snd (.snd (.fst .outer)))))) e1
        (.pair (wordTree y) (wordTree b)) 9 := Within.outer.left.right.right.right.right.right
    -- The source's arguments are already paired in this frame.
    have branch := branchRun_body A B low target t w y b e1 (sz (d:=cand.2) (by omega))
    have go := Within.app Within.lam
      (Within.mk a (Within.mk l (Within.mk p (Within.mk count (Within.mk w'
        (Within.mk (Within.literal (y:=integer 2)) pair)))))) branch
    let e2 := push (runTree wordTree cand) seedSquare e1
    have a2 : Within (.fst (register 2)) e2 (num A) 7 := (Ancestor.reg (.above (.above .here))).left
    have l2 : Within (.fst (.snd (register 2))) e2 (wordTree low) 8 := (Ancestor.reg (.above (.above .here))).right.left
    have val : Within (.fst .arg) e2 (wordTree cand.1) 3 := Within.arg.left
    have sq := multiply_counted a2 l2 val val (sz (d:=squared.2) (by omega))
    change Within _ _ _ (7+8+3+3+multiplyWork B*squared.2+5) at sq
    let e3 := push (runTree wordTree squared) seedCompare e2
    have a3 : Within (.fst (register 3)) e3 (num A) 9 := (Ancestor.reg (.above (.above (.above .here)))).left
    have t3 : Within (.fst (.snd (.snd (register 3)))) e3 (wordTree target) 11 :=
      (Ancestor.reg (.above (.above (.above .here)))).right.right.left
    have val3 : Within (.fst .arg) e3 (wordTree squared.1) 3 := Within.arg.left
    have eq := compare_word_counted a3 val3 t3 (sz (d:=cmp) (by omega))
    change Within _ _ _ (9+3+11+wordWork B*cmp+5) at eq
    let e4 := push (.pair (.bit (decide (squared.1=target))) (num cmp)) seedCharge e3
    have a4 : Within (.fst (register 4)) e4 (num A) 11 := (Ancestor.reg (.above (.above (.above (.above .here))))).left
    have g4 : Within (.snd (register 3)) e4 (num good.2) 9 := (Ancestor.reg (.above (.above (.above .here)))).right
    have c4 : Within (.snd (register 2)) e4 (num cand.2) 7 := (Ancestor.reg (.above (.above .here))).right
    have s4 : Within (.snd (register 1)) e4 (num squared.2) 5 := (Ancestor.reg (.above .here)).right
    have e4' : Within (.snd (register 0)) e4 (num cmp) 3 := Within.arg.right
    have h4 : Within (.fst (register 0)) e4 (.bit (decide (squared.1=target))) 3 := Within.arg.left
    have answer : Within (.branch (.fst (register 0)) (.literal .nil) (.mk (.fst (register 2)) (.literal .nil))) e4
        (optionTree wordTree (if squared.1=target then some cand.1 else none)) 15 := by
      by_cases h : squared.1=target
      · rw [decide_eq_true h] at h4
        rw [if_pos h]
        have a' : Within (.fst (register 2)) e4 (wordTree cand.1) 7 := (Ancestor.reg (.above (.above .here))).left
        exact (Within.yes h4 (Within.mk a' Within.literal)).mono (by omega)
      · rw [decide_eq_false h] at h4
        rw [if_neg h]
        exact (Within.no h4 Within.literal).mono (by omega)
    have reads : Reads e4 [(.snd (register 3)),(.snd (register 2)),(.snd (register 1)),(.snd (register 0)),suc (.fst (register 4))]
        (good.2+(cand.2+(squared.2+(cmp+((A+1)+0))))) (9+(7+(5+(3+(11+15*B+6+1))))) :=
      .cons g4 (.cons c4 (.cons s4 (.cons e4' (.cons (suc_small a4 msize) .nil))))
    have sum_eq : good.2+(cand.2+(squared.2+(cmp+((A+1)+0))))=S := by simp only [S,Nat.add_zero,Nat.add_assoc]
    have paid := reads.run (sum_eq.symm ▸ bound)
    rw [sum_eq] at paid
    have final := Within.mk answer paid
    have eql := Within.app Within.lam eq final
    have sql := Within.app Within.lam sq eql
    rw [yes] at test
    have run := Within.app Within.lam check
      (Within.yes
        (a:=.mk (.literal .nil) (plus (.snd .arg) (suc (.fst (.fst .outer)))))
        test (Within.app Within.lam go sql))
    rw [exactResult]
    refine run.mono ?_
    change _≤R*(good.2+cand.2+squared.2+cmp+(A+1))
    simp only [List.length_cons,List.length_nil]
    rw [Nat.mul_add R (good.2+cand.2+squared.2+cmp),Nat.mul_add R (good.2+cand.2+squared.2),
      Nat.mul_add R (good.2+cand.2),Nat.mul_add R good.2 cand.2]
    have cc := Nat.mul_le_mul_right good.2 (show checkRunWork B≤R by unfold R seedWork seedCore; omega)
    have rr := Nat.mul_le_mul_right cand.2 (show branchRunWork B≤R by unfold R seedWork seedCore; omega)
    have ss := Nat.mul_le_mul_right squared.2 (show multiplyWork B≤R by unfold R seedWork seedCore; omega)
    have qq := Nat.mul_le_mul_right cmp (show wordWork B≤R by unfold R seedWork seedCore; omega)
    dsimp only [cand] at rr ⊢
    omega

theorem seed_counted {M L P I W Y C ρ : T} {A B i j k l r s u t : ℕ}
    {low target w y b : Word}
    (a : Within M ρ (num A) i) (low' : Within L ρ (wordTree low) j)
    (target' : Within P ρ (wordTree target) k) (t' : Within I ρ (num t) l)
    (w' : Within W ρ (wordTree w) r) (y' : Within Y ρ (wordTree y) s) (b' : Within C ρ (wordTree b) u)
    (fit : (seedRun A low target t w y b).2.size≤B) :
    Within (seedCode M L P I W Y C) ρ (runTree (optionTree wordTree) (seedRun A low target t w y b))
      (i+j+k+l+r+s+u+seedWork B*(seedRun A low target t w y b).2+8) :=
  (Within.app Within.lam (Within.mk a (Within.mk low' (Within.mk target' (Within.mk t'
    (Within.mk w' (Within.mk y' b')))))) (seed_body A B low target t w y b ρ fit)).mono (by omega)

end BitYReconstruct
