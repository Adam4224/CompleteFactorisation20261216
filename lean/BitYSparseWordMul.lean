module

public import BitYSparseWalk

@[expose] public section

/-! Counted schoolbook multiplication on word lists. The clock argument
bounds the bit lengths of counters. The induction charges every recursive
list traversal to the exact work in the source receipt. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}


def mulJoined : T :=
  .mk (.fst .arg)
    (plus (plus (plus (.snd (index 2)) (.snd (index 1))) (.snd .arg)) (lit 2))
def mulScaled : T :=
  .app (.lam mulJoined) (walk addBody (.fst .arg) (.mk (lit 0) (.fst (index 1))))
def mulTail : T :=
  .app (.lam mulScaled) (walk scaleBody (.fst (.fst (index 1))) (.snd (index 1)))
def mulBody : T :=
  .branch (.fst .arg) (.mk (lit 0) (lit 1))
    (.app (.lam mulTail) (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))
def scaleSteps (B n : ℕ) := (n+1)*(16*tick B)

theorem mul_body (ha : RW a x) (hb : RW b y) (ok : (mulRun b a).2≤B) (ρ : T) :
    Priced RW mulBody (push (.pair x y) mulBody ρ) (mulRun b a)
      (scaleSteps B (mulRun b a).2) := by
  induction a generalizing x with
  | nil =>
    change x=.nil at ha
    subst x
    rw [mulRun]
    exact ⟨.nil,(Within.arg.left.no (Within.literal.mk .literal)).mono
      (by simp [scaleSteps,tick]; omega),rfl⟩
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    let t := mulRun b a
    let s := scaleRun d b
    let j := addRun s.1 (0::t.1)
    change t.2+s.2+j.2+2≤B at ok
    let env := push (.pair (.pair u x) y) mulBody ρ
    obtain ⟨v,ev,hv⟩ := ih hx (show t.2≤B by omega)
    have recd := (Within.self (x:=.pair (.pair u x) y)).app
      (Within.arg.left.right.mk Within.arg.right) ev
    let tail := T.pair v (num t.2)
    let et := push tail mulTail env
    have ab := idx 1 (.pair (.pair u x) y) (env:=et) rfl
    obtain ⟨l,el,hl⟩ := scale_word hu hb (show s.2≤B by omega) ab.left.left ab.right
    let scaled := T.pair l (num s.2)
    let es := push scaled mulScaled et
    have saved := idx 1 tail (env:=es) rfl
    have shift : RW (0::t.1) (.pair (num 0) v) := ⟨_,_,rfl,rfl,hv⟩
    obtain ⟨z,ez,hz⟩ := add_word hl shift (show j.2≤B by omega)
      Within.arg.left (Within.literal.mk saved.left)
    let ej := push (.pair z (num j.2)) mulJoined es
    have first := idx 2 tail (env:=ej) rfl
    have second := idx 1 scaled (env:=ej) rfl
    have ts := plusB first.right second.right (show t.2+s.2≤B by omega)
    have tsj := plusB ts Within.arg.right (show t.2+s.2+j.2≤B by omega)
    have out := Within.arg.left.mk (plusB tsj .literal ok)
    refine ⟨z,(Within.arg.left.yes (Within.lam.app recd
      (Within.lam.app el (Within.lam.app ez out)))).mono ?_,hz⟩
    change _≤scaleSteps B (t.2+s.2+j.2+2)
    simp only [steps,scaleSteps,Nat.add_mul,one_mul,mul_left_comm _ 3 (tick _),
      mul_left_comm _ 16 (tick _)]
    unfold j s t tick
    omega

theorem mul_word (ha : RW a x) (hb : RW b y) (ok : (mulRun b a).2≤B)
    (ea : Within p ρ x i) (eb : Within q ρ y j) :
    Priced RW (walk mulBody p q) ρ (mulRun b a) (i+j+scaleSteps B (mulRun b a).2+3) := by
  obtain ⟨t,et,ht⟩ := mul_body ha hb ok ρ
  exact ⟨_,(Within.lam.app (ea.mk eb) et).mono (by omega),ht⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.mul_word
