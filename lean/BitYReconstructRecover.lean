module

public import BitYReconstructRecoverDebit
public import BitYReconstructTriples

@[expose] public section

/-! The charged square recovery reuses the transformed target and
the measured height across the seed search. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitYScalar (optionTree)
open LiteralPublicOrder (Word)
open LiteralPublicSquare (bound)
open BitPublicOrderClock (Run)
open BitPublicLiftClock (recoverRun targetRun triplesRun seedRun)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def recoverJoin : T :=
  let cached := T.fst .outer
  let old := T.fst (.snd (.snd .outer))
  let A := T.fst old
  let targetFee := T.snd (.fst cached)
  let degree := T.fst (.snd cached)
  let height := T.snd (.snd cached)
  .app (.lam billThree) (.mk .arg (.mk targetFee (recoveryBudgetDebit A degree height)))

def recoverSearch : T :=
  let old := T.fst .outer
  let A := T.fst old
  let low := T.fst (.snd old)
  let target := T.fst (.fst .arg)
  let d := T.fst (.snd .arg)
  let rounds := sz (.snd (.snd .arg))
  .app (.lam recoverJoin) (seedTriplesCode A d rounds low target (powNat (natural 2) d))

def recoverLoop : T :=
  let A := T.fst .arg
  let low := T.fst (.snd .arg)
  let p := T.snd (.snd .arg)
  .app (.lam recoverSearch) (.mk (targetCode A low p) (.mk (measureWord low) (heightBudget low p)))

def recoverCode (A L P : T) : T := .app (.lam recoverLoop) (.mk A (.mk L P))
def recoverWork (B : ℕ) := seedTriplesWork B+targetWork B+feeBook B+1000*B+9000

theorem recover_counted {A L P ρ : T} {a B i j k : ℕ} {low p : Word}
    (ha : Within A ρ (num a) i) (lo : Within L ρ (wordTree low) j) (hp : Within P ρ (wordTree p) k)
    (len : p.length≤low.length) (width : low.length+1≤B) (fit : (recoverRun a low p).2.size≤B) :
    Within (recoverCode A L P) ρ (runTree (optionTree wordTree) (recoverRun a low p))
      (i+j+k+recoverWork B*(recoverRun a low p).2) := by
  let d := low.length
  let h := (bound low p+1).natAbs.size
  let t := targetRun a low p
  let s := triplesRun a d (seedRun a low t.1 h.size)
  let fee := heightFee a low p
  let total := t.2+s.2+fee
  have exact_result : recoverRun a low p=(s.1,total) := rfl
  have size {x : ℕ} (hx : x≤t.2+s.2+fee) : x.size≤B := (Nat.size_le_size hx).trans fit
  have fitFee := size (x:=fee) (by omega)
  obtain ⟨_,dl,hn,whole⟩ := heightFee_bounds a low p
  change d+1≤fee at dl
  change h+1≤fee at hn
  change 128*(d+1)^3≤fee at whole
  have feePos : 0<fee := by omega
  let packet : T := .pair (num a) (.pair (wordTree low) (wordTree p))
  let e := push packet recoverLoop ρ
  have av : Within (.fst .arg) e (num a) 3 := Within.arg.left
  have lv : Within (.fst (.snd .arg)) e (wordTree low) 4 := Within.arg.right.left
  have pv : Within (.snd (.snd .arg)) e (wordTree p) 4 := Within.arg.right.right
  have target : Within (targetCode (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))) e (runTree wordTree t)
      (3+4+4+targetWork B*t.2) := target_counted av lv pv (size (x:=t.2) (by omega))
  have height : Within (heightBudget (.fst (.snd .arg)) (.snd (.snd .arg))) e (num h) (4+4+100*fee) :=
    height_counted a lv pv len
  have deg : Within (measureWord (.fst (.snd .arg))) e (num d) (4+d*(15*B+18)+6) :=
    word_length lv (size (x:=d) (by omega))
  let cache := T.pair (runTree wordTree t) (.pair (num d) (num h))
  let e' := push cache recoverSearch e
  have aq : Within (.fst (.fst .outer)) e' (num a) 5 := Within.outer.left.left
  have lq : Within (.fst (.snd (.fst .outer))) e' (wordTree low) 6 := Within.outer.left.right.left
  have tgt : Within (.fst (.fst .arg)) e' (wordTree t.1) 4 := Within.arg.left.left
  have dq : Within (.fst (.snd .arg)) e' (num d) 4 := Within.arg.right.left
  have hq : Within (.snd (.snd .arg)) e' (num h) 4 := Within.arg.right.right
  have rounds := size_apply hq
  have count : Within (powNat (natural 2) (.fst (.snd .arg))) e' (num (2^d)) (1+4+4*fee) := by
    have w := Nat.mul_le_mul_left 4 whole
    have z := power_two_visit d
    exact (pow_apply (Within.literal (y:=num 2)) dq).mono (by omega)
  have sz : (2^d).size≤B := by rwa [Nat.size_pow]
  have found := triples_counted aq dq rounds lq tgt count sz (size (x:=s.2) (by omega))
  change Within _ _ (runTree (optionTree wordTree) s)
    (5+5+4+(4+38*h.size+6)+6+4+(1+4+4*fee)+seedTriplesWork B*s.2+30) at found
  let e'' := push (runTree (optionTree wordTree) s) recoverJoin e'
  have ax : Within (.fst (.fst (.snd (.snd .outer)))) e'' (num a) 7 := Within.outer.right.right.left.left
  have dx : Within (.fst (.snd (.fst .outer))) e'' (num d) 6 := Within.outer.left.right.left
  have hx : Within (.snd (.snd (.fst .outer))) e'' (num h) 6 := Within.outer.left.right.right
  have tx : Within (.snd (.fst (.fst .outer))) e'' (num t.2) 6 := Within.outer.left.left.right
  have sx : Within .arg e'' (runTree (optionTree wordTree) s) 2 := Within.arg
  have debit := recovery_debit_counted ax dx hx fitFee
  have bill := bill_three (optionTree wordTree s.1) e'' (a:=t.2) (b:=s.2) (c:=fee)
    (size (by omega)) (size (by omega)) (size (by omega)) (size (by omega))
  have join := Within.app Within.lam (Within.mk sx (Within.mk tx debit)) bill
  have body := Within.app Within.lam (Within.mk target (Within.mk deg height))
    (Within.app Within.lam found join)
  have out := Within.app Within.lam (Within.mk ha (Within.mk lo hp)) body
  have hsz : h.size≤B := size (x:=h) (by omega)
  have widthWork := Nat.mul_le_mul_right (15*B+18) (show d≤fee by omega)
  have tickets := Nat.le_mul_of_pos_right (feeBook B+198*B+500) feePos
  have cost₁ : (104*fee+fee*(15*B+18))+(feeBook B+198*B+500)*fee≤recoverWork B*fee := by
    rw [Nat.mul_comm fee (15*B+18),←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold recoverWork; omega)
  have cost₂ := Nat.mul_le_mul_right t.2 (show targetWork B≤recoverWork B by unfold recoverWork; omega)
  have cost₃ := Nat.mul_le_mul_right s.2 (show seedTriplesWork B≤recoverWork B by unfold recoverWork; omega)
  refine out.mono ?_
  change _ ≤ i+j+k+recoverWork B*(t.2+s.2+fee)
  rw [Nat.mul_add (recoverWork B) (t.2+s.2),Nat.mul_add (recoverWork B) t.2]
  omega

end BitYReconstruct
#print axioms BitYReconstruct.recover_counted
