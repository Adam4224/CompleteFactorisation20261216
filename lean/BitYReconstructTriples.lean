module

public import BitYReconstructSeed
public import BitYReconstructTripleScan
public import BitYReconstructDigits

@[expose] public section

/-! Each public seed attempt decodes its three retained addresses
and adds the source counter debit. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitYScalar (optionTree)
open LiteralPublicOrder (Word)
open PublicSquareSeedCounter (digits)
open BitPublicOrderClock (Run)
open BitPublicLiftClock (seedRun triplesRun)

set_option maxRecDepth 22000
set_option maxHeartbeats 6900000

def addressDebit (M D : T) := times (dimensionDebit M D) (suc D)
def addressFee (A d : ℕ) := 16*(A+1)*(d+1)^2

theorem address_fee_len (A d : ℕ) : d+1≤addressFee A d := by
  have hl := dimension_length A d
  have p : dimensionFee A d≤dimensionFee A d*(d+1) :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ d)
  exact hl.trans (p.trans_eq (by unfold dimensionFee addressFee; ring))

theorem address_debit_counted {M D ρ : T} {A B d i j : ℕ}
    (m : Within M ρ (num A) i) (r : Within D ρ (num d) j) (fit : (addressFee A d).size≤B) :
    Within (addressDebit M D) ρ (num (addressFee A d)) (i+j+j+2*feeBook B) := by
  have hd := address_fee_len A d
  have hf : dimensionFee A d≤addressFee A d := by
    unfold dimensionFee addressFee
    rw [pow_two,←Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ d)
  have cap {x : ℕ} (h : x≤addressFee A d) : x.size≤B := (Nat.size_le_size h).trans fit
  have raw := times_small (dimension_counted m r (cap hf)) (suc_small r (cap ((Nat.le_succ _).trans hd)))
    (cap hf) (cap hd)
  unfold addressFee
  rw [pow_two,←Nat.mul_assoc]
  exact raw.mono (by unfold feeBook; nlinarith)

def addressAfter : T :=
  let A := T.fst (.snd (.snd .outer))
  let d := T.fst (.snd (.snd (.snd .outer)))
  .mk (.fst .arg) (plus (.snd .arg) (addressDebit A d))

def addressLoop : T :=
  let A := T.fst .outer
  let d := T.fst (.snd .outer)
  let t := T.fst (.snd (.snd .outer))
  let low := T.fst (.snd (.snd (.snd .outer)))
  let target := T.snd (.snd (.snd (.snd .outer)))
  let w := digitsCode d (.fst .arg)
  let y := digitsCode d (.fst (.snd .arg))
  let b := digitsCode d (.snd (.snd .arg))
  .app (.lam addressAfter) (seedCode A low target t w y b)

def addressCapture (M D I L P : T) : T := .mk M (.mk D (.mk I (.mk L P)))
def addressEnv (A d t : ℕ) (low target : Word) : T :=
  .pair (num A) (.pair (num d) (.pair (num t) (.pair (wordTree low) (wordTree target))))

def attemptWork (B : ℕ) := seedWork B+2*feeBook B+1000*B+2000

def seedAttempt (A d : ℕ) (low target : Word) (t i j b : ℕ) : Run (Option Word) :=
  let r := seedRun A low target t (digits d i) (digits d j) (digits d b)
  (r.1,r.2+addressFee A d)

theorem address_call (A d t B i j b : ℕ) (low target : Word)
    (fit : (seedAttempt A d low target t i j b).2.size≤B) :
    Call (.pair addressLoop (addressEnv A d t low target)) (.pair (num i) (.pair (num j) (num b)))
      (runTree (optionTree wordTree) (seedAttempt A d low target t i j b))
      (attemptWork B*(seedAttempt A d low target t i j b).2) := by
  let seed := seedRun A low target t (digits d i) (digits d j) (digits d b)
  let fee := addressFee A d
  let e := push (.pair (num i) (.pair (num j) (num b))) addressLoop (addressEnv A d t low target)
  have small {x : ℕ} (h : x≤seed.2+fee) : x.size≤B := (Nat.size_le_size h).trans fit
  have df : d+1≤fee := address_fee_len A d
  have fw : d.size≤B := small (by omega)
  have a : Within (.fst .outer) e (num A) 4 := Within.outer.left
  have dd : Within (.fst (.snd .outer)) e (num d) 5 := Within.outer.right.left
  have tt : Within (.fst (.snd (.snd .outer))) e (num t) 6 := Within.outer.right.right.left
  have l : Within (.fst (.snd (.snd (.snd .outer)))) e (wordTree low) 7 := Within.outer.right.right.right.left
  have p : Within (.snd (.snd (.snd (.snd .outer)))) e (wordTree target) 7 := Within.outer.right.right.right.right
  have iv : Within (.fst .arg) e (num i) 3 := Within.arg.left
  have jv : Within (.fst (.snd .arg)) e (num j) 4 := Within.arg.right.left
  have bv : Within (.snd (.snd .arg)) e (num b) 4 := Within.arg.right.right
  have body := seed_counted a l p tt (digits_counted dd iv fw) (digits_counted dd jv fw)
    (digits_counted dd bv fw) (small (x:=seed.2) (by omega))
  let e' := push (runTree (optionTree wordTree) seed) addressAfter e
  have aa : Within (.fst (.snd (.snd .outer))) e' (num A) 6 := Within.outer.right.right.left
  have ad : Within (.fst (.snd (.snd (.snd .outer)))) e' (num d) 7 := Within.outer.right.right.right.left
  have sp : Within (.snd .arg) e' (num seed.2) 3 := Within.arg.right
  have debit := address_debit_counted aa ad (small (x:=fee) (by omega))
  have plus' := plus_small sp debit (small (by omega)) (small (by omega))
  have result := Within.mk Within.arg.left plus'
  have run := Within.app Within.lam body result
  have nd := Nat.mul_le_mul_right (15*B+45) (show d≤fee by omega)
  have np := Nat.le_mul_of_pos_right (2*feeBook B+80*B+160) (show 0<fee by omega)
  have room : 3*(fee*(15*B+45))+(2*feeBook B+80*B+160)*fee≤attemptWork B*fee := by
    rw [show 3*(fee*(15*B+45))=(45*B+135)*fee by ring,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold attemptWork; omega)
  have h := Nat.mul_le_mul_right seed.2 (show seedWork B≤attemptWork B by unfold attemptWork; omega)
  refine .body (run.mono ?_)
  change 1+(4+7+7+6+(5+3+d*(15*B+45)+8)+(5+4+d*(15*B+45)+8)+(5+4+d*(15*B+45)+8)
    +seedWork B*seed.2+8)+(3+(3+(6+7+7+2*feeBook B)+80*B+24)+1)+1 ≤ attemptWork B*(seed.2+fee)
  rw [Nat.mul_add (attemptWork B) seed.2 fee]
  omega

def seedTriplesCode (M D I L P C : T) : T :=
  scanTriple M C (.mk (.literal addressLoop) (addressCapture M D I L P))

def seedTriplesWork (B : ℕ) := tripleWork B (attemptWork B)

theorem triples_counted {M D I L P C ρ : T} {A d t B i j k l m n : ℕ} {low target : Word}
    (ma : Within M ρ (num A) i) (hd : Within D ρ (num d) j) (ht : Within I ρ (num t) k)
    (lo : Within L ρ (wordTree low) l) (ta : Within P ρ (wordTree target) m)
    (fuel : Within C ρ (num (2^d)) n) (width : (2^d).size≤B)
    (fit : (triplesRun A d (seedRun A low target t)).2.size≤B) :
    Within (seedTriplesCode M D I L P C) ρ
      (runTree (optionTree wordTree) (triplesRun A d (seedRun A low target t)))
      (i+i+j+k+l+m+n+seedTriplesWork B*(triplesRun A d (seedRun A low target t)).2+30) := by
  let test := seedAttempt A d low target t
  have eq : tripleResult A (2^d) test = triplesRun A d (seedRun A low target t) := rfl
  have hc : Within (.mk (.literal addressLoop) (addressCapture M D I L P)) ρ
      (.pair addressLoop (addressEnv A d t low target)) (1+(i+(j+(k+(l+m+1)+1)+1)+1)+1) :=
    Within.mk Within.literal (Within.mk ma (Within.mk hd (Within.mk ht (Within.mk lo ta))))
  have all := scan_triple_counted wordTree test ma fuel hc width (eq.symm ▸ fit)
    (fun a y b=>by
      have h := address_fee_len A d
      dsimp only [test, seedAttempt]
      omega)
    (fun a y b _ _ _ h=>address_call A d t B a y b low target h)
  rw [eq] at all
  exact all.mono (by unfold seedTriplesWork; omega)

end BitYReconstruct

#print axioms BitYReconstruct.triples_counted
