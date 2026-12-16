module

public import BitYSparseWord

@[expose] public section

/-! Counted evaluations of the list-based word cursors. Every recursive
call supplies both the coefficient data and the actual charged work. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}


def scaleCons : T :=
  .mk (.mk (andCode (.fst (index 1)) (.fst (.snd (index 1)))) (.fst .arg)) (inc (.snd .arg))
def scaleBody : T :=
  .branch (.snd .arg) (.mk (lit 0) (lit 0))
    (.app (.lam scaleCons) (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))

theorem scale_body {d : ZMod 2} (hd : RZ 2 d y) (ha : RW a x) (ok : (scaleRun d a).2≤B)
    (ρ : T) : Priced RW scaleBody (push (.pair y x) scaleBody ρ) (scaleRun d a)
      (steps B (scaleRun d a).2) := by
  induction a generalizing x with
  | nil =>
    change x=.nil at ha
    subst x
    rw [scaleRun]
    exact ⟨.nil,(Within.arg.right.no (Within.literal.mk .literal)).mono
      (by simp [steps,tick]; omega),rfl⟩
  | cons e a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    simp only [scaleRun] at ok ⊢
    obtain ⟨t,et,ht⟩ := ih hx (by omega)
    let env := push (.pair y (.pair u x)) scaleBody ρ
    let sub := push (.pair t (num (scaleRun d a).2)) scaleCons env
    have pair := idx 1 (.pair y (.pair u x)) (env:=sub) rfl
    have digit := and_eval hd hu pair.left pair.right.left
    have cons := (digit.mk Within.arg.left).mk (inc_eval Within.arg.right ok)
    have recd := (Within.self (x:=.pair y (.pair u x))).app
      (Within.arg.left.mk Within.arg.right.right) et
    refine ⟨_,(Within.arg.right.yes (Within.lam.app recd cons)).mono ?_,_,_,rfl,rfl,ht⟩
    simp only [steps,Nat.add_mul,one_mul]
    unfold tick
    omega

theorem scale_word {d : ZMod 2} (hd : RZ 2 d y) (ha : RW a x) (ok : (scaleRun d a).2≤B)
    (ea : Within p ρ y i) (eb : Within q ρ x j) :
    Priced RW (walk scaleBody p q) ρ (scaleRun d a) (i+j+steps B (scaleRun d a).2+3) := by
  obtain ⟨t,et,ht⟩ := scale_body hd ha ok ρ
  exact ⟨_,(Within.lam.app (ea.mk eb) et).mono (by omega),ht⟩

def shiftCons : T := .mk (.mk (lit 0) (.fst .arg)) (plus (.snd .arg) (lit 2))
def shiftBody : T :=
  .branch (.fst .arg) (.mk (.snd .arg) (lit 0))
    (.app (.lam shiftCons) (.app .self (.mk (.app predCode (.fst .arg)) (.snd .arg))))

theorem shift_body (ha : RW a x) (hn : n≤B) (ok : (shiftRun a n).2≤B) (ρ : T) :
    Priced RW shiftBody (push (.pair (num n) x) shiftBody ρ) (shiftRun a n)
      (steps B (shiftRun a n).2) := by
  induction n with
  | zero =>
    rw [shiftRun,num_zero]
    exact ⟨_,(Within.arg.left.no (Within.arg.right.mk .literal)).mono
      (by simp [steps,tick]; omega),ha⟩
  | succ n ih =>
    simp only [shiftRun] at ok ⊢
    obtain ⟨t,et,ht⟩ := ih (by omega) (by omega)
    let env := push (.pair (num (n+1)) x) shiftBody ρ
    let sub := push (.pair t (num (shiftRun a n).2)) shiftCons env
    have ew : Within (.snd .arg) sub (num (shiftRun a n).2) 3 := Within.arg.right
    have cons := ((Within.literal (y:=num 0)).mk Within.arg.left).mk (plusB ew .literal ok)
    have recd := (Within.self (x:=.pair (num (n+1)) x)).app
      ((predB Within.arg.left hn).mk Within.arg.right) et
    refine ⟨_,(Within.arg.left.positive (Nat.succ_pos n) (Within.lam.app recd cons)).mono ?_,
      _,_,rfl,rfl,ht⟩
    simp only [steps,Nat.add_mul,one_mul]
    unfold tick
    omega

theorem shift_word (ha : RW a x) (hn : n≤B) (ok : (shiftRun a n).2≤B)
    (ea : Within p ρ (num n) i) (eb : Within q ρ x j) :
    Priced RW (walk shiftBody p q) ρ (shiftRun a n) (i+j+steps B (shiftRun a n).2+3) := by
  obtain ⟨t,et,ht⟩ := shift_body ha hn ok ρ
  exact ⟨_,(Within.lam.app (ea.mk eb) et).mono (by omega),ht⟩


def lookupCons : T := .mk (.fst .arg) (inc (.snd .arg))
def lookupBody : T :=
  .branch (.snd .arg) (.mk (lit 0) (lit 1))
    (.branch (.fst .arg) (.mk (.fst (.snd .arg)) (lit 1))
      (.app (.lam lookupCons)
        (.app .self (.mk (.app predCode (.fst .arg)) (.snd (.snd .arg))))))

theorem lookup_body (ha : RW a x) (hn : n≤B) (ok : (getRun n a).2≤B) (ρ : T) :
    Priced (RZ 2) lookupBody (push (.pair (num n) x) lookupBody ρ) (getRun n a)
      (steps B (getRun n a).2) := by
  induction a generalizing n x with
  | nil =>
    change x=.nil at ha
    subst x
    rw [getRun]
    exact ⟨.nil,(Within.arg.right.no (Within.literal.mk .literal)).mono
      (by simp [steps,tick]; omega),rfl⟩
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    cases n with
    | zero =>
      rw [getRun,num_zero]
      exact ⟨u,(Within.arg.right.yes (Within.arg.left.no
        (Within.arg.right.left.mk .literal))).mono (by simp [steps,tick]; omega),hu⟩
    | succ n =>
      simp only [getRun] at ok ⊢
      obtain ⟨t,et,ht⟩ := ih hx (n:=n) (by omega) (by omega)
      let env := push (.pair (num (n+1)) (.pair u x)) lookupBody ρ
      let sub := push (.pair t (num (getRun n a).2)) lookupCons env
      have ew : Within (.snd .arg) sub (num (getRun n a).2) 3 := Within.arg.right
      have cons := Within.arg.left.mk (inc_eval ew ok)
      have recd := (Within.self (x:=.pair (num (n+1)) (.pair u x))).app
        ((predB Within.arg.left hn).mk Within.arg.right.right) et
      refine ⟨_,(Within.arg.right.yes (Within.arg.left.positive (Nat.succ_pos n)
        (Within.lam.app recd cons))).mono ?_,ht⟩
      simp only [steps,Nat.add_mul,one_mul]
      unfold tick
      omega

theorem lookup_word (ha : RW a x) (hn : n≤B) (ok : (getRun n a).2≤B)
    (ea : Within p ρ (num n) i) (eb : Within q ρ x j) :
    Priced (RZ 2) (walk lookupBody p q) ρ (getRun n a) (i+j+steps B (getRun n a).2+3) := by
  obtain ⟨t,et,ht⟩ := lookup_body ha hn ok ρ
  exact ⟨_,(Within.lam.app (ea.mk eb) et).mono (by omega),ht⟩


def takeCons : T := .mk (.mk (.fst (.snd (index 1))) (.fst .arg)) (inc (.snd .arg))
def takeBody : T :=
  .branch (.snd .arg) (.mk (lit 0) (lit 0))
    (.branch (.fst .arg) (.mk (lit 0) (lit 0))
      (.app (.lam takeCons)
        (.app .self (.mk (.app predCode (.fst .arg)) (.snd (.snd .arg))))))

theorem take_body (ha : RW a x) (hn : n≤B) (ok : (takeRun n a).2≤B) (ρ : T) :
    Priced RW takeBody (push (.pair (num n) x) takeBody ρ) (takeRun n a)
      (steps B (takeRun n a).2) := by
  induction a generalizing n x with
  | nil =>
    change x=.nil at ha
    subst x
    cases n <;> rw [takeRun] <;>
      exact ⟨.nil,(Within.arg.right.no (Within.literal.mk .literal)).mono
        (by simp [steps,tick]; omega),rfl⟩
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    cases n with
    | zero =>
      rw [takeRun,num_zero]
      exact ⟨.nil,(Within.arg.right.yes (Within.arg.left.no
        (Within.literal.mk .literal))).mono (by simp [steps,tick]; omega),rfl⟩
    | succ n =>
      simp only [takeRun] at ok ⊢
      obtain ⟨t,et,ht⟩ := ih hx (n:=n) (by omega) (by omega)
      let env := push (.pair (num (n+1)) (.pair u x)) takeBody ρ
      let sub := push (.pair t (num (takeRun n a).2)) takeCons env
      have ew : Within (.snd .arg) sub (num (takeRun n a).2) 3 := Within.arg.right
      have pair := idx 1 (.pair (num (n+1)) (.pair u x)) (env:=sub) rfl
      have cons := (pair.right.left.mk Within.arg.left).mk (inc_eval ew ok)
      have recd := (Within.self (x:=.pair (num (n+1)) (.pair u x))).app
        ((predB Within.arg.left hn).mk Within.arg.right.right) et
      refine ⟨_,(Within.arg.right.yes (Within.arg.left.positive (Nat.succ_pos n)
        (Within.lam.app recd cons))).mono ?_,_,_,rfl,hu,ht⟩
      simp only [steps,Nat.add_mul,one_mul]
      unfold tick
      omega

theorem take_word (ha : RW a x) (hn : n≤B) (ok : (takeRun n a).2≤B)
    (ea : Within p ρ (num n) i) (eb : Within q ρ x j) :
    Priced RW (walk takeBody p q) ρ (takeRun n a) (i+j+steps B (takeRun n a).2+3) := by
  obtain ⟨t,et,ht⟩ := take_body ha hn ok ρ
  exact ⟨_,(Within.lam.app (ea.mk eb) et).mono (by omega),ht⟩


end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.take_word
