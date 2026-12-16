module

public import BitYReconstructQuotient
public import BitYReconstructWordSupport

@[expose] public section

/-! Divisibility short circuits at the first mismatch and returns the
debit for exactly the tested prefix, including the mismatch. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run width addTicks)
open BitPublicLiftClock (divideTicks dividesRun compareTicks)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def truth (b : Bool) : T := .literal (.bit b)
def zeroIntBody : T := .branch (.fst .arg)
  (.branch (.snd .arg) (truth true) (truth false)) (truth false)
def zeroInt (P : T) : T := .app (.lam zeroIntBody) P
def eqInt (P Q : T) : T := zeroInt (subInt P Q)
def dvdInt (Q P : T) : T := zeroInt (modInt P Q)

theorem zero_int {P ρ : T} {x : ℤ} {i : ℕ} (h : Within P ρ (integer x) i) :
    Within (zeroInt P) ρ (.bit (decide (x=0))) (i+12) := by
  cases x with
  | ofNat n =>
    let e := push (integer (Int.ofNat n)) zeroIntBody ρ
    have sg : Within (.fst .arg) e .nil 3 := Within.arg.left
    have hx : Within (.snd .arg) e (num n) 3 := Within.arg.right
    cases n with
    | zero =>
      change Within (zeroInt P) ρ (.bit true) (i+12)
      have z : Within (.snd .arg) e .nil 3 := by simpa only [num_zero] using hx
      exact (Within.app Within.lam h (Within.no sg (Within.no z Within.literal))).mono (by omega)
    | succ n =>
      have nz : (Int.ofNat (n+1):ℤ)≠0 := by
        change ((n+1:ℕ):ℤ)≠0
        exact_mod_cast Nat.succ_ne_zero n
      rw [decide_eq_false nz]
      exact (Within.app Within.lam h
        (Within.no sg (Within.positive hx (Nat.zero_lt_succ n) Within.literal))).mono (by omega)
  | negSucc n =>
    rw [decide_eq_false (show Int.negSucc n ≠ 0 by omega)]
    exact (Within.app Within.lam h (Within.yes Within.arg.left Within.literal)).mono (by omega)

theorem eq_int {P Q ρ : T} {x y : ℤ} {i j : ℕ}
    (h : Within P ρ (integer x) i) (k : Within Q ρ (integer y) j) :
    Within (eqInt P Q) ρ (.bit (decide (x=y))) (i+j+12*addTicks 0 x y) := by
  rw [show decide (x=y)=decide (x-y=0) from decide_eq_decide.mpr (sub_eq_zero.symm)]
  unfold addTicks width
  exact (zero_int (sub_int h k)).mono (by omega)

theorem dvd_int {Q P ρ : T} {q x : ℤ} {i j : ℕ} (h : Within Q ρ (integer q) i)
    (k : Within P ρ (integer x) j) :
    Within (dvdInt Q P) ρ (.bit (decide (q∣x))) (i+j+20*divideTicks 0 x q+12) := by
  rw [show decide (q∣x)=decide (x%q=0) from decide_eq_decide.mpr Int.dvd_iff_emod_eq_zero]
  have v := int_div_fee 0 x q
  exact (zero_int (mod_int k h)).mono (by omega)

def dividesAfterTest : T :=
  let paid := T.snd .arg
  let call := T.app (.snd .outer) (.snd (.fst .outer))
  let finish := T.mk (.fst (.snd .arg)) (plus (.fst .arg) (.snd (.snd .arg)))
  .branch (.fst .arg) (.mk (truth false) paid) (.app (.lam finish) (.mk paid call))

def dividesLoop : T :=
  let A := T.fst .outer
  let q := T.snd .outer
  let a := T.fst .arg
  .branch .arg (.mk (truth true) (suc A))
    (.app (.lam dividesAfterTest) (.mk (dvdInt q a) (divDebit A a q)))

def dividesCode (M Q P : T) := T.app (.mk (.literal dividesLoop) (.mk M Q)) P

def dividesEnv (A : ℕ) (q : ℤ) (p : Word) :=
  push (wordTree p) dividesLoop (.pair (num A) (integer q))

theorem divides_one {A B : ℕ} {a q : ℤ} {e : T}
    (m : Within (.fst .outer) e (num A) 4)
    (c : Within (.snd .outer) e (integer q) 4)
    (x : Within (.fst .arg) e (integer a) 3)
    (fit : (divideTicks A a q).size≤B) :
    Within (.mk (dvdInt (.snd .outer) (.fst .arg)) (divDebit (.fst .outer) (.fst .arg) (.snd .outer))) e
      (.pair (.bit (decide (q∣a))) (num (divideTicks A a q)))
      (divideItemWork B*divideTicks A a q) := by
  have d := dvd_int c x
  have fee := div_debit m x c fit
  have h : divideTicks 0 a q≤divideTicks A a q := by unfold divideTicks; gcongr; omega
  have w := divide_ticks_width A a q
  have pos : 0 < divideTicks A a q := by omega
  have more := Nat.le_mul_of_pos_right (feeBook B+60) pos
  have room : 156*divideTicks A a q+(feeBook B+60)*divideTicks A a q≤
      divideItemWork B*divideTicks A a q := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold divideItemWork; omega)
  have priced := Nat.mul_le_mul_left 20 h
  exact (Within.mk d fee).mono (by omega)

theorem divides_loop_counted (A B : ℕ) (q : ℤ) (p : Word) (fit : (dividesRun A q p).2.size≤B) :
    Within dividesLoop (dividesEnv A q p) (runTree T.bit (dividesRun A q p))
      (divideWordWork B*(dividesRun A q p).2) := by
  induction p with
  | nil =>
    let e := dividesEnv A q []
    have m : Within (.fst .outer) e (num A) 4 := Within.outer.left
    have h : A.size≤B := (Nat.size_le_size (Nat.le_succ A)).trans fit
    have branch : Within dividesLoop e (.pair (.bit true) (num (A+1))) (15*B+15) :=
      (Within.no (Within.arg (x:=.nil) (f:=.pair dividesLoop (.pair (num A) (integer q))))
      (Within.mk (Within.literal (y:=.bit true)) (suc_small m h))
      ).mono (by omega)
    have large := Nat.le_mul_of_pos_right (divideWordWork B) (show 0<A+1 by omega)
    have enough : 15*B+15≤divideWordWork B := by unfold divideWordWork loopOver; omega
    exact branch.mono (show _≤divideWordWork B*(A+1) from by
      omega)
  | cons a p ih =>
    let tol := divideTicks A a q
    let f := (dividesRun A q p).2
    let e := dividesEnv A q (a::p)
    have hx : Within .arg e (wordTree (a::p)) 2 := Within.arg
    have m : Within (.fst .outer) e (num A) 4 := Within.outer.left
    have c : Within (.snd .outer) e (integer q) 4 := Within.outer.right
    have x : Within (.fst .arg) e (integer a) 3 := Within.arg.left
    have pos : 0<tol := by have w := divide_ticks_width A a q; unfold tol; omega
    have space := Nat.le_mul_of_pos_right (loopOver B+100) pos
    have room : 80*B+100≤(loopOver B+100)*tol :=
      (show 80*B+100≤loopOver B+100 by unfold loopOver; omega).trans space
    have split : divideWordWork B*tol = divideItemWork B*tol+(loopOver B+100)*tol := by
      rw [← Nat.add_mul]
      simp only [divideWordWork,Nat.add_assoc]
    by_cases hd : q∣a
    · have sz : (tol+f).size≤B := by simpa only [dividesRun,if_pos hd] using fit
      have ht := (Nat.size_le_size (Nat.le_add_right tol f)).trans sz
      have hf := (Nat.size_le_size (Nat.le_add_left f tol)).trans sz
      have test := divides_one m c x ht
      rw [decide_eq_true hd] at test
      change Within _ e _ (divideItemWork B*tol) at test
      let arg := T.pair (.bit true) (num tol)
      let env := push arg dividesAfterTest e
      let answer := runTree T.bit (dividesRun A q p)
      have suffix := ih (show (dividesRun A q p).2.size≤B from hf)
      change Within _ _ answer (divideWordWork B*f) at suffix
      have recur : Within (.app (.snd .outer) (.snd (.fst .outer))) env answer
          (10+divideWordWork B*f) := by
         exact (Within.app Within.outer.right Within.outer.left.right suffix).mono (by omega)
      let write := T.mk (.fst (.snd .arg)) (plus (.fst .arg) (.snd (.snd .arg)))
      let entry := push (.pair (num tol) answer) write env
      have left : Within (.fst .arg) entry (num tol) 3 := Within.arg.left
      have right : Within (.snd (.snd .arg)) entry (num f) 4 := Within.arg.right.right
      have good := Within.mk Within.arg.right.left (plus_small left right ht hf)
      have read : Within (.fst .arg) env (.bit true) 3 := Within.arg.left
      have act := Within.yes (a:=.mk (truth false) (.snd .arg)) read
        (Within.app Within.lam (Within.mk Within.arg.right recur) good)
      have out := Within.yes (a:=.mk (truth true) (suc (.fst .outer))) hx (Within.app Within.lam test act)
      rw [dividesRun,if_pos hd]
      refine out.mono ?_
      change _≤divideWordWork B*(tol+f)
      rw [Nat.mul_add,split]
      omega
    · have sz : tol.size≤B := by simpa only [dividesRun,if_neg hd] using fit
      have test := divides_one m c x sz
      rw [decide_eq_false hd] at test
      change Within _ e _ (divideItemWork B*tol) at test
      let env := push (.pair (.bit false) (num tol)) dividesAfterTest e
      have read : Within (.fst .arg) env .nil 3 := Within.arg.left
      have act : Within dividesAfterTest env (.pair (.bit false) (num tol)) 9 :=
        (Within.no read (Within.mk Within.literal Within.arg.right)).mono (by omega)
      have out := Within.yes (a:=.mk (truth true) (suc (.fst .outer))) hx (Within.app Within.lam test act)
      rw [dividesRun,if_neg hd]
      refine out.mono ?_
      change _≤divideWordWork B*tol
      rw [split]
      omega

theorem divides_counted {M Q P ρ : T} {A B i j k : ℕ} {q : ℤ} {p : Word}
    (m : Within M ρ (num A) i) (hq : Within Q ρ (integer q) j) (hp : Within P ρ (wordTree p) k)
    (fit : (dividesRun A q p).2.size≤B) :
    Within (dividesCode M Q P) ρ (runTree T.bit (dividesRun A q p))
      (i+j+k+divideWordWork B*(dividesRun A q p).2+4) :=
  (Within.app (Within.mk Within.literal (Within.mk m hq)) hp
    (divides_loop_counted A B q p fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.divides_counted
