module

public import BitYSparseMarked

@[expose] public section

/-! Last branch of the checker. Materialize the projection, execute
binary sparse validation, and return the keyed list only on success. -/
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
open BitSparsePaidCheck (check Budget)
variable {v : Vector m w} {d : Fin w} {bw : Table c (List (Fin m))} {a : Fin m}

def emitCode (m a v b : T) :=
  T.branch (get v a) (lit 0) (.branch b (lit 0) (.mk (walk keyedBody m v) (lit 0)))

theorem emit_eval {z : Table m (ZMod 2)} {b : Bool} (hv : RPacked m z x)
    (em : Within p ρ (num m) i) (ea : Within q ρ (num a.val) j)
    (ev : Within r ρ x k) (eb : Within s ρ (.bit b) l) :
    ∃ t, Within (emitCode p q r s) ρ t (i+j+2*k+l+22*m.size+keyedCost m+30) ∧
      RO BinaryRows (if z.get a=1 ∧ b=true then some (keyed z) else none) t := by
  obtain ⟨u,eu,hu⟩ := get_eval hv ev a ea
  rcases bits_cases (z.get a) with no|yes
  · rw [no] at hu ⊢
    change u=.nil at hu
    subst u
    rw [ite_eq_right (by simp)]
    exact ⟨.nil,(eu.no .literal).mono (by omega),rfl⟩
  · rw [yes] at hu ⊢
    change u=num 1 at hu
    subst u
    cases b with
    | false =>
      rw [ite_eq_right (by simp)]
      exact ⟨.nil,(eu.positive (by decide) (eb.no .literal)).mono (by omega),rfl⟩
    | true =>
      rw [ite_eq_left (by simp)]
      obtain ⟨z,ez,hz⟩ := keyed_counted hv em ev
      exact ⟨_,(eu.positive (by decide) (eb.yes (ez.mk (Within.literal (y:=.nil))))).mono
        (by omega),z,rfl,hz⟩

def finishOut : T :=
  receipt (emitCode (argM (.fst (index 3))) (argA (.fst (index 3))) (.fst (index 2)) (.fst .arg))
    (plus (plus (plus (plus (plus (.snd (.snd (index 3))) (fee (index 2))) (fee (index 1)))
      (fee .arg)) (times (lit 6) (argM (.fst (index 3))))) (lit 16))
def finishZero : T := .app (.lam finishOut) (walk binBody (argC (.fst (index 2))) (.fst .arg))
def finishProduct : T := .app (.lam finishZero)
  (binaryCode (argC (.fst (index 1))) (argB (.fst (index 1))) (.fst .arg))
def finishBody : T := .app (.lam finishProduct)
  (projectCode (argM (.fst .arg)) (argV (.fst .arg)) (.fst (.snd .arg)))

def finishCost (m c S w B : ℕ) :=
  projectCost m w+binaryCost c m S+binTestCost c+22*m.size+keyedCost m+6*tick B+240

theorem finish_counted {n : ℕ} (h : Registered bw a v x)
    (ok : (finishCheck bw a v d n).2≤B) (ρ : T) :
    Checked finishBody (push (.pair x (.pair (num d.val) (num n))) finishBody ρ)
      (finishCheck bw a v d n) (finishCost m c (edges bw.get).length w B) := by
  let P := projected v d
  let Q := binMatrix bw P.value
  let Z := binZero Q.value
  change n+P.work+Q.work+Z.work+6*m+16≤B at ok
  let args := T.pair x (.pair (num d.val) (num n))
  let env := push args finishBody ρ
  have s : Within (.fst .arg) env x 3 := Within.arg.left
  obtain ⟨u,eu,hu⟩ := project_counted (d:=d) h.hv (h.em s) s.snd.snd
    Within.arg.right.left
  let prod := push (paid u P.work) finishProduct env
  have r := (idx 1 args (env:=prod) rfl).left
  obtain ⟨q,eq,hq⟩ := binary_eval h.hb hu (h.ec r) r.snd.fst Within.arg.left
  let test := push (paid q Q.work) finishZero prod
  have t := (idx 2 args (env:=test) rfl).left
  have ez := bin_test hq (h.ec t) Within.arg.left
  let out := push (paid (.bit Z.value) Z.work) finishOut test
  have cap := idx 3 args (env:=out) rfl
  have up := idx 2 (paid u P.work) (env:=out) rfl
  have uq := idx 1 (paid q Q.work) (env:=out) rfl
  have em := h.em cap.left
  obtain ⟨result,er,hr⟩ := emit_eval (a:=a) (b:=Z.value) hu em (h.ea cap.left) up.left Within.arg.left
  have ep := plusB cap.right.right up.right.left (show n+P.work≤B by omega)
  have es := plusB ep uq.right.left (show n+P.work+Q.work≤B by omega)
  have et := plusB es Within.arg.right.left (show n+P.work+Q.work+Z.work≤B by omega)
  have six := times_eval (Within.literal (y:=num 6)) em
  have bill := plusB (plusB et six (show n+P.work+Q.work+Z.work+6*m≤B by omega)) .literal ok
  refine ⟨result,(Within.lam.app eu (Within.lam.app eq
    (Within.lam.app ez (paid_eval er bill)))).mono ?_,hr⟩
  have := Nat.size_le_size (show m≤B by omega)
  rw [show Nat.size 6=3 by decide]
  unfold finishCost tick
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.finish_counted
