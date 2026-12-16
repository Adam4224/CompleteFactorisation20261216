module

public import BitYSparseMatrix
public import BitYArithmeticSub

@[expose] public section

/-! A uniform counter bound for linked binary-word runs. The term
`tick B` includes arithmetic and control for one traversal step. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}


abbrev RW := RL (RZ 2)
def tick (B : ℕ) := 256*(B.size+1)

def Priced {α : Type} (R : Rel α) (p ρ : T) (v : Run α) (c : ℕ) : Prop :=
  ∃ t,Within p ρ (.pair t (num v.2)) c ∧ R v.1 t

theorem plusB (h : Within p ρ (num n) i) (g : Within q ρ (num m) j) (ok : n+m≤B) :
    Within (plus p q) ρ (num (n+m)) (i+j+tick B) := by
  have := Nat.size_le_size (show n≤B by omega)
  have := Nat.size_le_size (show m≤B by omega)
  apply (plus_eval h g).mono
  unfold tick
  omega

theorem predB (h : Within p ρ (num (n+1)) i) (ok : n+1≤B) :
    Within (.app predCode p) ρ (num n) (i+tick B) := by
  obtain ⟨_,le,e⟩ := h
  have f := BitYArithmetic.pred_counted e
  rw [Nat.add_sub_cancel] at f
  have := Nat.size_le_size ok
  apply Within.mono f
  unfold tick
  omega

def minus (p q : T) : T := .app (.app subCode p) q
theorem minusB (h : Within p ρ (num n) i) (g : Within q ρ (num m) j)
    (hn : n≤B) (hm : m≤B) : Within (minus p q) ρ (num (n-m)) (i+j+tick B) := by
  obtain ⟨_,le,e⟩ := h
  obtain ⟨_,lt,f⟩ := g
  have := Nat.size_le_size hn
  have := Nat.size_le_size hm
  apply Within.mono (BitYArithmetic.sub_counted e f)
  unfold tick
  omega

def inc (p : T) := plus p (lit 1)
theorem inc_eval (h : Within p ρ (num n) i) (ok : n+1≤B) :
    Within (inc p) ρ (num (n+1)) (i+1+tick B) :=
  plusB h .literal ok

def andCode (p q : T) : T := .branch p (lit 0) q
theorem and_eval {a b : ZMod 2} (ha : RZ 2 a x) (hb : RZ 2 b y)
    (h : Within p ρ x i) (g : Within q ρ y j) :
    Within (andCode p q) ρ (residue 2 (a*b)) (i+j+2) := by
  rcases bits_cases a with rfl|rfl
  · rw [zero_mul]
    change x=.nil at ha
    subst x
    exact (h.no .literal).mono (by omega)
  · rw [one_mul]
    change x=num 1 at ha
    change y=residue 2 b at hb
    subst x y
    exact (h.positive (by decide) g).mono (by omega)

def addCons : T :=
  .mk (.mk (xorCode (.fst (.fst (index 1))) (.fst (.snd (index 1)))) (.fst .arg))
    (inc (.snd .arg))
def addBody : T :=
  .branch (.fst .arg) (.mk (.snd .arg) (lit 0))
    (.branch (.snd .arg) (.mk (.fst .arg) (lit 0))
      (.app (.lam addCons) (.app .self (.mk (.snd (.fst .arg)) (.snd (.snd .arg))))))
def walk (p q r : T) : T := .app (.lam p) (.mk q r)
def steps (B n : ℕ) := (n+1)*(3*tick B)

theorem add_body (ha : RW a x) (hb : RW b y) (ok : (addRun a b).2≤B) (ρ : T) :
    Priced RW addBody (push (.pair x y) addBody ρ) (addRun a b) (steps B (addRun a b).2) := by
  induction a generalizing x b y with
  | nil =>
    change x=.nil at ha
    subst x
    rw [addRun]
    exact ⟨y,(Within.arg.left.no (Within.arg.right.mk .literal)).mono
      (by simp [steps,tick]; omega),hb⟩
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    cases b with
    | nil =>
      change y=.nil at hb
      subst y
      rw [addRun] <;> simp
      exact ⟨_,(Within.arg.left.yes (Within.arg.right.no (Within.arg.left.mk .literal))).mono
        (by simp [steps,tick]; omega),u,x,rfl,hu,hx⟩
    | cons e b =>
      obtain ⟨v,y,rfl,hv,hy⟩ := hb
      simp only [addRun] at ok ⊢
      obtain ⟨t,et,ht⟩ := ih hx hy (by omega)
      let env := push (.pair (.pair u x) (.pair v y)) addBody ρ
      let sub := push (.pair t (num (addRun a b).2)) addCons env
      have pair := idx 1 (.pair (.pair u x) (.pair v y)) (env:=sub) rfl
      have digit := xor_eval hu hv pair.left.left pair.right.left
      have cons := (digit.mk Within.arg.left).mk (inc_eval Within.arg.right ok)
      have recd := (Within.self (x:=.pair (.pair u x) (.pair v y))).app (Within.arg.left.right.mk Within.arg.right.right) et
      refine ⟨_,(Within.arg.left.yes (Within.arg.right.yes (Within.lam.app recd cons))).mono ?_,
        _,_,rfl,rfl,ht⟩
      simp only [steps,Nat.succ_mul]
      unfold tick
      omega

theorem add_word (ha : RW a x) (hb : RW b y) (ok : (addRun a b).2≤B)
    (ea : Within p ρ x i) (eb : Within q ρ y j) :
    Priced RW (walk addBody p q) ρ (addRun a b) (i+j+steps B (addRun a b).2+3) := by
  obtain ⟨t,et,ht⟩ := add_body ha hb ok ρ
  exact ⟨_,(Within.lam.app (ea.mk eb) et).mono (by omega),ht⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.add_word
