module

public import BitYReconstructEntry
public import BitYReconstructOrder
public import BitYReconstructWordSupport
public import BitYReconstructSequence

@[expose] public section

/-! Merge adjacent equal rational keys, retaining the exact comparison
and signed-addition debits at each suffix. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicRational (Entry code)
open BitPublicBackendClock (combineRun)
open BitPublicOrderClock (Run addTicks width)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

def compareKeyFee (A l r : ℕ) := 64*(A+1)*(l.size+r.size+1)^2
def compareKeyDebit (M L R : T) : T :=
  let both := suc (plus (sz L) (sz R))
  times (times (natural 64) (suc M)) (times both both)

theorem compare_key_width (A l r : ℕ) : l.size+r.size+1≤compareKeyFee A l r := by
  let s := l.size+r.size+1
  have pos : 0<s := by unfold s; omega
  change s≤64*(A+1)*s^2
  rw [pow_two]
  exact (Nat.le_mul_of_pos_right s pos).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem compare_key_debit {M L R ρ : T} {A B l r i j k : ℕ}
    (m : Within M ρ (num A) i) (l' : Within L ρ (num l) j) (r' : Within R ρ (num r) k)
    (fit : (compareKeyFee A l r).size≤B) :
    Within (compareKeyDebit M L R) ρ (num (compareKeyFee A l r))
      (i+j+j+k+k+76*(l.size+r.size)+feeBook B) := by
  let top := 64*(A+1)
  let s := l.size+r.size+1
  have pos : 0<s := by unfold s; omega
  have cap := compare_key_width A l r
  have sq : s*s≤compareKeyFee A l r := by
    change _ ≤ top*s^2
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (by unfold top; positivity)
  have bound {t : ℕ} (h : t≤compareKeyFee A l r) : t.size≤B := (Nat.size_le_size h).trans fit
  have top' : top≤compareKeyFee A l r := Nat.le_mul_of_pos_right _ (pow_pos pos 2)
  have A' : A+1≤top := Nat.le_mul_of_pos_left _ (by decide)
  have v : 64≤top := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ A)
  have hx := times_small (Within.literal (y:=num 64))
    (suc_small m (bound ((Nat.le_succ _).trans (A'.trans top')))) (bound (v.trans top')) (bound (A'.trans top'))
  have w : s≤compareKeyFee A l r := cap
  have nw : l.size≤s := by unfold s; omega
  have sw : r.size≤s := by unfold s; omega
  have h := plus_small (size_apply l') (size_apply r') (bound (nw.trans w)) (bound (sw.trans w))
  have pair := suc_small h (bound ((Nat.le_succ _).trans w))
  have sqr := times_small pair pair (bound w) (bound w)
  have out := times_small hx sqr (bound top') (bound sq)
  unfold compareKeyFee
  rw [pow_two]
  exact out.mono (by unfold feeBook; nlinarith)

def rationalKeep : T :=
  .mk (.mk (.fst (register 2)) (.fst (register 1))) (plus (.snd (register 1)) (.snd .arg))

def rationalMerge : T :=
  let p := T.fst (register 2)
  let q := T.fst (.fst (register 1))
  let tail := T.snd (.fst (register 1))
  let a := T.snd (.snd p)
  let b := T.snd (.snd q)
  let A := T.snd (.snd (.snd (.snd .outer)))
  let total := plus (.snd (register 1)) (.snd .arg)
  let head := T.mk (.fst p) (.mk (.fst (.snd p)) (addInt a b))
  .mk (.mk head tail) (plus total (addDebit A a b))

def combineAfterKey : T := .branch (.fst .arg) rationalKeep rationalMerge

def combineAfterTail : T :=
  let p := T.fst (.fst .outer)
  let A := T.snd (.snd .outer)
  let tail := T.fst .arg
  let l := T.fst p
  let r := T.fst (.fst tail)
  .branch tail (.mk (.mk p (.literal .nil)) (plus (.snd .arg) (suc A)))
    (.app (.lam combineAfterKey) (.mk (.app (.app eqCode l) r) (compareKeyDebit A l r)))

def combineLoop : T :=
  .branch .arg (.mk (.literal .nil) (suc .outer))
    (.app (.lam combineAfterTail) (.app .self (.snd .arg)))

def combineEntries (M P : T) := T.app (.mk (.literal combineLoop) M) P
def combineEnv (A : ℕ) (xs : List Entry) :=
  push (listTree entryTree xs) combineLoop (num A)

def combineLocal (B : ℕ) := 3*feeBook B+1200*B+1900
def combineWork (B : ℕ) := combineLocal B+100

theorem combine_key_step {A B : ℕ} (p q : Entry) (rest ps : List Entry) (debit : ℕ)
    (hi : (debit+compareKeyFee A (code p.1) (code q.1)).size≤B)
    (hadd : code p.1=code q.1 →
      (debit+compareKeyFee A (code p.1) (code q.1)+addTicks A p.2 q.2).size≤B) :
    let c := compareKeyFee A (code p.1) (code q.1)
    let z := (if code p.1=code q.1 then ((p.1,p.2+q.2)::rest,debit+c+addTicks A p.2 q.2)
       else (p::q::rest,debit+c))
    Within combineAfterTail (push (runTree (listTree entryTree) (q::rest,debit))
      combineAfterTail (combineEnv A (p::ps))) (runTree (listTree entryTree) z)
      (combineLocal B*(c+(if code p.1=code q.1 then addTicks A p.2 q.2 else 0))) := by
  let c := compareKeyFee A (code p.1) (code q.1)
  let t := addTicks A p.2 q.2
  let result := runTree (listTree entryTree) (q::rest,debit)
  let e := push result combineAfterTail (combineEnv A (p::ps))
  let lc := T.fst (.fst (.fst .outer))
  let rc := T.fst (.fst (.fst .arg))
  have a : Within (.snd (.snd .outer)) e (num A) 5 := Within.outer.right.right
  have l : Within lc e (num (code p.1)) 6 := Within.outer.left.left.left
  have r : Within rc e (num (code q.1)) 5 := Within.arg.left.left.left
  have wr : (code p.1).size+(code q.1).size+1≤c := compare_key_width A _ _
  have pos : 0<c := by omega
  have widthCost : min (code p.1).size (code q.1).size≤c := (min_le_left _ _).trans (by omega)
  have hc := (Nat.size_le_size (Nat.le_add_left c debit)).trans hi
  have hd := (Nat.size_le_size (Nat.le_add_right debit c)).trans hi
  have pairBound : Within (.mk (.app (.app eqCode lc) rc) (compareKeyDebit (.snd (.snd .outer)) lc rc)) e
      (.pair (.bit (decide (code p.1=code q.1))) (num c)) (152*c+feeBook B+150) := by
    have hs := Nat.mul_le_mul_left 76 widthCost
    exact (Within.mk (eq_apply l r) (compare_key_debit a l r hc)).mono (by omega)
  let e' := push (.pair (.bit (decide (code p.1=code q.1))) (num c)) combineAfterKey e
  have old : Within (.snd (register 1)) e' (num debit) 5 := (Ancestor.reg (.above .here)).right
  have fee : Within (.snd .arg) e' (num c) 3 := Within.arg.right
  have sum := plus_small old fee hd hc
  have left : Within (.fst (register 2)) e' (entryTree p) 7 := (Ancestor.reg (.above (.above .here))).left
  have ht : Within (.fst (register 1)) e' (listTree entryTree (q::rest)) 5 := (Ancestor.reg (.above .here)).left
  have right : Within (.fst (.fst (register 1))) e' (entryTree q) 6 := ht.left
  have tail : Within (.snd (.fst (register 1))) e' (listTree entryTree rest) 6 := ht.right
  have test : Within (.fst .arg) e' (.bit (decide (code p.1=code q.1))) 3 := Within.arg.left
  have localFee : 152*c+(2*feeBook B+200*B+500)≤combineLocal B*c := by
    have once := Nat.le_mul_of_pos_right (2*feeBook B+200*B+500) pos
    apply (Nat.add_le_add_left once _).trans
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold combineLocal; omega)
  let emptyTail := T.mk (.mk (.fst (.fst .outer)) (.literal .nil))
    (plus (.snd .arg) (suc (.snd (.snd .outer))))
  by_cases h : code p.1=code q.1
  · rw [decide_eq_true h] at test
    have A' : Within (.snd (.snd (.snd (.snd .outer)))) e' (num A) 7 := Within.outer.right.right.right.right
    have sa : Within (.snd (.snd (.fst (register 2)))) e' (integer p.2) 9 := left.right.right
    have sb : Within (.snd (.snd (.fst (.fst (register 1))))) e' (integer q.2) 8 := right.right.right
    have big := hadd h
    have small {n : ℕ} (le : n≤debit+c+t) : n.size≤B := (Nat.size_le_size le).trans big
    have add := add_int sa sb
    have addFee := add_debit A' sa sb (small (n:=t) (by omega))
    have bill := plus_small sum addFee hi (small (n:=t) (by omega))
    have val := Within.mk (Within.mk left.left (Within.mk left.right.left add)) tail
    have aWidth : width p.2+width q.2+1≤t := add_ticks_width A p.2 q.2
    have realCost : 121*(p.2.natAbs.size+q.2.natAbs.size)+125≤10*t := int_add_fee A p.2 q.2
    have merge : Within rationalMerge e' (.pair (listTree entryTree ((p.1,p.2+q.2)::rest)) (num (debit+c+t)))
        (78*t+feeBook B+160*B+260) := (Within.mk val bill).mono (by omega)
    have run := Within.yes (a:=rationalKeep) test merge
    have out := Within.yes (a:=emptyTail) Within.arg.left (Within.app Within.lam pairBound run)
    simp only [ite_eq_left h]
    refine out.mono ?_
    change _ ≤ combineLocal B*(c+t)
    rw [Nat.mul_add (combineLocal B) c t]
    have ht' : 78*t≤combineLocal B*t := Nat.mul_le_mul_right _ (by unfold combineLocal; omega)
    omega
  · rw [decide_eq_false h] at test
    have keep : Within rationalKeep e' (.pair (listTree entryTree (p::q::rest)) (num (debit+c))) (80*B+55) :=
      (Within.mk (Within.mk left ht) sum).mono (by omega)
    have run := Within.no (b:=rationalMerge) test keep
    have out := Within.yes (a:=emptyTail) Within.arg.left (Within.app Within.lam pairBound run)
    simp only [ite_eq_right h,Nat.add_zero]
    exact out.mono (show _ ≤ combineLocal B*c from by omega)


private theorem combine_join {A B : ℕ} {p : Entry} {ps : List Entry} {r y : Run (List Entry)}
    {extra : ℕ} (pos : 0<extra) (bill : y.2=r.2+extra)
    (tail : Within combineLoop (combineEnv A ps) (runTree (listTree entryTree) r) (combineWork B*r.2))
    (step : Within combineAfterTail (push (runTree (listTree entryTree) r)
       combineAfterTail (combineEnv A (p::ps))) (runTree (listTree entryTree) y)
       (combineLocal B*extra)) :
    Within combineLoop (combineEnv A (p::ps)) (runTree (listTree entryTree) y)
      (combineWork B*y.2) := by
  have arg := Within.arg (x:=listTree entryTree (p::ps)) (f:=.pair combineLoop (num A))
  have prev := Within.app Within.self arg.right tail
  exact (Within.yes arg (Within.app Within.lam prev step)).mono (by
    rw [bill,Nat.mul_add (combineWork B)]
    have pad : combineLocal B*extra+100 ≤ combineWork B*extra := by
      unfold combineWork
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
    omega)

theorem combine_loop_counted (A B : ℕ) (xs : List Entry) (fit : (combineRun A xs).2.size ≤ B) :
    Within combineLoop (combineEnv A xs) (runTree (listTree entryTree) (combineRun A xs))
      (combineWork B*(combineRun A xs).2) := by
  induction xs with
  | nil =>
    change (A+1).size ≤ B at fit
    have m := Within.outer (x:=T.nil) (f:=combineLoop) (ρ:=num A)
    have pay := suc_small m ((Nat.size_le_size (Nat.le_succ A)).trans fit)
    exact (Within.no Within.arg (Within.mk .literal pay)).mono (by
      apply le_trans _ (Nat.le_mul_of_pos_right (combineWork B) (Nat.succ_pos A))
      unfold combineWork combineLocal
      omega)
  | cons p ps ih =>
    rw [combineRun] at fit ⊢
    generalize h : combineRun A ps = r at fit ih ⊢
    obtain ⟨rows,cost⟩ := r
    cases rows with
    | nil =>
      change (cost+(A+1)).size ≤ B at fit
      have sm {u : ℕ} (h : u≤cost+(A+1)) : u.size ≤ B := (Nat.size_le_size h).trans fit
      let e := combineEnv A (p::ps)
      have arg := Within.arg (x:=runTree (listTree entryTree) ([],cost)) (f:=.pair combineAfterTail e)
      have ctx := Within.outer (x:=runTree (listTree entryTree) ([],cost)) (f:=combineAfterTail) (ρ:=e)
      have pay := plus_small arg.right (suc_small ctx.right.right (sm (by omega)))
        (sm (by omega)) (sm (by omega))
      refine combine_join (extra:=A+1) (Nat.succ_pos A) rfl (ih (sm (by omega))) ?_
      exact (Within.no arg.left (Within.mk (Within.mk ctx.left.left .literal) pay)).mono (by
        apply le_trans _ (Nat.le_mul_of_pos_right (combineLocal B) (Nat.succ_pos A))
        unfold combineLocal
        omega)
    | cons q rest =>
      let c := compareKeyFee A (code p.1) (code q.1)
      let t := addTicks A p.2 q.2
      have pos : 0<c := (Nat.succ_pos _).trans_le (compare_key_width A _ _)
      change (if code p.1=code q.1 then
        ((p.1,p.2+q.2)::rest,cost+c+t) else (p::q::rest,cost+c)).2.size ≤ B at fit
      have hi : (cost+c).size ≤ B := by
        split at fit
        · exact (Nat.size_le_size (Nat.le_add_right _ t)).trans fit
        · exact fit
      have hadd (eq : code p.1=code q.1) : (cost+c+t).size ≤ B := by
        rw [ite_eq_left eq] at fit
        exact fit
      have step := combine_key_step p q rest ps cost hi hadd
      have tail := ih ((Nat.size_le_size (Nat.le_add_right _ c)).trans hi)
      refine combine_join (extra:=c+(if code p.1=code q.1 then t else 0))
        (by omega) ?_ tail step
      change (if code p.1=code q.1 then
        ((p.1,p.2+q.2)::rest,cost+c+t) else (p::q::rest,cost+c)).2 = cost+(c+(if code p.1=code q.1 then t else 0))
      split <;> simp only [Nat.add_assoc,Nat.add_zero]

theorem combine_counted {M P ρ : T} {A B i j : ℕ} {xs : List Entry}
    (m : Within M ρ (num A) i) (h : Within P ρ (listTree entryTree xs) j)
    (fit : (combineRun A xs).2.size≤B) :
    Within (combineEntries M P) ρ (runTree (listTree entryTree) (combineRun A xs))
      (i+j+combineWork B*(combineRun A xs).2+3) :=
  (Within.app (Within.mk Within.literal m) h (combine_loop_counted A B xs fit)).mono (by omega)

end BitYReconstruct
#print axioms BitYReconstruct.combine_counted
