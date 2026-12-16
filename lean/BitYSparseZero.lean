module

public import BitYSparseKrylov
public import BitSparsePaidCheck

@[expose] public section

/-! A short-circuit zero test of a packed field element. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseScalarSlotTrace (isZeroRun)
def flag (b : Bool) := T.literal (T.bit b)
def zeroTail : T := .mk (.fst .arg) (plus (lit 1) (.snd .arg))
def zeroBody : T :=
  .branch .arg (.mk (flag true) (lit 1))
    (.branch (.fst .arg) (.app (.lam zeroTail) (.app .self (.snd .arg))) (.mk (flag false) (lit 1)))

def result (x : Bool) (w : ℕ) : T := .pair (.bit x) (num w)

theorem zero_body {a : Word} (ha : RW a x) (ok : (isZeroRun a).2≤B) (ρ : T) :
    Within zeroBody (push x zeroBody ρ) (result (isZeroRun a).1 (isZeroRun a).2)
      (steps B (isZeroRun a).2) := by
  induction a generalizing x with
  | nil =>
    change x=.nil at ha
    subst x
    rw [isZeroRun]
    exact (Within.arg.no (Within.literal.mk .literal)).mono (by simp [steps,tick]; omega)
  | cons d a ih =>
    obtain ⟨v,x,rfl,hv,hx⟩ := ha
    rcases bits_cases d with rfl|rfl
    · change v=.nil at hv
      subst v
      simp only [isZeroRun,ite_true] at ok ⊢
      have recd := (Within.self (x:=.pair .nil x)).app Within.arg.right (ih hx (by omega))
      apply (Within.arg.yes (Within.arg.left.no (Within.lam.app recd
        (Within.arg.left.mk (plusB .literal Within.arg.right ok))))).mono
      simp only [steps,Nat.add_mul,one_mul]
      unfold tick
      omega
    · change v=num 1 at hv
      subst v
      simp only [isZeroRun,one_ne_zero,ite_false]
      exact (Within.arg.yes (Within.arg.left.positive (by decide)
        (Within.literal.mk .literal))).mono (by simp [steps,tick]; omega)

def zeroOut : T :=
  receipt (.fst .arg) (plus (.snd .arg) (times (lit 4) (inc (.fst (index 1)))))
def zeroTest : T :=
  .app (.lam zeroOut) (.app (.lam zeroBody) (unpackCode (.fst .arg) (.snd .arg)))
def zeroCode (w a : T) := walk zeroTest w a
def zeroCost (w : ℕ) :=
  let B := 8*(w+1)
  unpackCost w+steps B B+4*tick B

theorem zero_counted {a : Packed w} (ha : RPacked w a x)
    (ew : Within p ρ (num w) i) (ea : Within q ρ x j) :
    Within (zeroCode p q) ρ (paid (.bit (zero a).value) (zero a).work) (i+j+zeroCost w) := by
  let B := 8*(w+1)
  let b := SparseBitField.ofBlock (BitSparseCorePrice.unpack a)
  let val := isZeroRun b
  have ok : val.2+4*(w+1)≤B := (zero a).fits
  have le : val.2≤B := by omega
  let env := push (.pair (num w) x) zeroTest ρ
  have width : Within (.fst .arg) env (num w) 3 := Within.arg.left
  obtain ⟨u,eu,hu⟩ := unpack_eval ha width Within.arg.right
  have run := Within.lam.app eu (zero_body hu le env)
  let out := push (result val.1 val.2) zeroOut env
  have cap := idx 1 (.pair (num w) x) (env:=out) rfl
  have fee := times_eval (Within.literal (y:=num 4)) (inc_eval cap.left (show w+1≤B by omega))
  have bill := plusB Within.arg.right fee ok
  apply (Within.lam.app (ew.mk ea) (Within.lam.app run (paid_eval Within.arg.left bill))).mono
  have bound : steps B val.2≤steps B B := Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
  have := Nat.size_le_size (show w+1≤B by omega)
  rw [show Nat.size 4=3 by decide]
  change _ ≤ i+j+(unpackCost w+steps B B+4*tick B)
  unfold val b at bound
  unfold tick
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.zero_counted
