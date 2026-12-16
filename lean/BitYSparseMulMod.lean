module

public import BitYSparseReduce

@[expose] public section

/-! Execute multiplication followed by reduction on actual word lists.
The operand-dependent slot count is computed alongside the result. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}


def lengthBody : T :=
  .branch .arg (lit 0) (inc (.app .self (.snd .arg)))

theorem length_body (ha : RW a x) (ok : a.length≤B) (ρ : T) :
    Within lengthBody (push x lengthBody ρ) (num a.length) (steps B a.length) := by
  induction a generalizing x with
  | nil =>
    change x=.nil at ha
    subst x
    exact (Within.arg.no .literal).mono (by simp [steps,tick]; omega)
  | cons d a ih =>
    obtain ⟨u,x,rfl,_,hx⟩ := ha
    rw [List.length_cons] at ok ⊢
    have recd := (Within.self (x:=.pair u x)).app Within.arg.right (ih hx (by omega))
    apply (Within.arg.yes (inc_eval recd ok)).mono
    simp only [steps,Nat.add_mul,one_mul]
    unfold tick
    omega

def modResult : T :=
  .mk (.fst .arg) (plus (plus (.snd (index 2)) (inc (index 1))) (.snd .arg))
def modLength : T :=
  .app (.lam modResult) (reduceCode (.fst (.fst (index 2))) (.snd (.fst (index 2)))
    (minus .arg (.snd (.fst (index 2)))) (.fst (index 1)))
def modProduct : T := .app (.lam modLength) (.app (.lam lengthBody) (.fst .arg))
def modBody : T :=
  .app (.lam modProduct) (walk mulBody (.fst (.snd .arg)) (.snd (.snd .arg)))
def modCode (f w a b : T) : T := .app (.lam modBody) (.mk (.mk f w) (.mk a b))
def modSteps (B m : ℕ) := (m+1)*(48*tick B)

theorem mod_word {u : T} {l : ℕ} (hf : RW f x) (ha : RW a y) (hb : RW b z)
    (hw : w≤B) (ok : (mulModRun f w a b).2≤B)
    (ef : Within p ρ x i) (ew : Within q ρ (num w) j)
    (ea : Within r ρ y k) (eb : Within u ρ z l) :
    Priced RW (modCode p q r u) ρ (mulModRun f w a b)
      (i+j+k+l+modSteps B (mulModRun f w a b).2) := by
  let t := mulRun b a
  let len := t.1.length
  let d := reduceRun f w (len-w) t.1
  change t.2+(len+1)+d.2≤B at ok
  let args := T.pair (.pair x (num w)) (.pair y z)
  let env := push args modBody ρ
  have first : Within (.fst (.snd .arg)) env y 4 := Within.arg.right.left
  obtain ⟨v,ev,hv⟩ := mul_word ha hb (show t.2≤B by omega) first Within.arg.right.right
  let uv := T.pair v (num t.2)
  let et := push uv modProduct env
  have el := Within.lam.app Within.arg.left (length_body hv (show len≤B by omega) et)
  let le := push (num len) modLength et
  have arg := idx 2 args (env:=le) rfl
  have val := idx 1 uv (env:=le) rfl
  have count := minusB Within.arg arg.left.right (show len≤B by omega) hw
  obtain ⟨s,es,hs⟩ := reduce_word hf hv (show w+(len-w)≤B by omega)
    (show d.2≤B by omega) arg.left.left arg.left.right count val.left
  let out := push (.pair s (num d.2)) modResult le
  have more := inc_eval (idx 1 (num len) (env:=out) rfl) (show len+1≤B by omega)
  have subtotal := plusB (idx 2 uv (env:=out) rfl).right more (show t.2+(len+1)≤B by omega)
  have bill := plusB subtotal Within.arg.right ok
  have run := Within.lam.app ((ef.mk ew).mk (ea.mk eb)) (Within.lam.app ev
    (Within.lam.app el (Within.lam.app es (Within.arg.left.mk bill))))
  refine ⟨_,run.mono ?_,hs⟩
  change _ ≤ i+j+k+l+modSteps B (t.2+(len+1)+d.2)
  simp only [steps,scaleSteps,reduceSteps,modSteps,Nat.add_mul,one_mul,
    mul_left_comm _ 3 (tick _),mul_left_comm _ 16 (tick _),
    mul_left_comm _ 40 (tick _),mul_left_comm _ 48 (tick _)]
  unfold d len t tick
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.mod_word
