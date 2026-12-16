module

public import BitYSparseZero

@[expose] public section

/-! A shared early-exit conjunction on an indexed family of charged
Boolean tests. Runtime accounts for callbacks and short-circuiting. -/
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
open BitSparsePaidValidation (all)
variable {P : Fin n→Bool} {g : (i : Fin n)→Paid (P i) k} {C : ℕ}

theorem all_zero (g : (i : Fin n)→Paid (P i) k) : (all g []).work=1 := by
  rw [all]
  exact work_mpr _ (charge true 1) rfl (by simp)

theorem all_next (g : (i : Fin n)→Paid (P i) k) (l : Fin n) (xs : List (Fin n)) :
    (all g (l::xs)).work=
      if (g l).value then (g l).work+(all g xs).work+3 else (g l).work+3 := by
  rw [all]
  split <;> simp_all

def allTail : T :=
  receipt (.fst .arg) (plus (plus (fee (index 1)) (fee .arg)) (lit 3))
def allStep : T :=
  .branch (.fst .arg) (receipt (flag false) (plus (fee .arg) (lit 3)))
    (.app (.lam allTail) (.app (.snd .outer)
      (.mk (.fst (index 1)) (.snd (.snd (index 1))))))
def allBody : T :=
  .branch (.snd .arg) (receipt (flag true) (lit 1))
    (.app (.lam allStep) (.app (.fst .arg) (.fst (.snd .arg))))

def allStepCost (B C : ℕ) := C+2*tick B+72

theorem all_body {xs : List (Fin n)}
    (each : ∀ l,Within p (push (num l.val) p q) (paid (.bit (g l).value) (g l).work) C)
    (hl : RL (RF n) xs x) (ok : (all g xs).work≤B) (ρ : T) :
    Within allBody (push (.pair (.pair p q) x) allBody ρ)
      (paid (.bit (xs.all P)) (all g xs).work) ((xs.length+1)*allStepCost B C) := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at hl
    subst x
    rw [all_zero,List.length_nil,zero_add,one_mul]
    exact (Within.arg.right.no (paid_eval .literal .literal)).mono (by unfold allStepCost; omega)
  | cons l xs ih =>
    obtain ⟨a,x,rfl,ha,hx⟩ := hl
    change a=num l.val at ha
    subst a
    let args := T.pair (.pair p q) (.pair (num l.val) x)
    let env := push args allBody ρ
    have fn : Within (.fst .arg) env (.pair p q) 3 := Within.arg.left
    have test := fn.app Within.arg.right.left (each l)
    rw [all_next] at ok ⊢
    conv => arg 3; arg 1; rw [List.all_cons,←(g l).agrees]
    rw [List.length_cons,Nat.succ_mul (xs.length+1) (allStepCost B C)]
    cases e : (g l).value with
    | false =>
      rw [e] at test ok
      simp only [Bool.false_eq_true,ite_false,Bool.false_and] at ok ⊢
      apply (Within.arg.right.yes (Within.lam.app test (Within.arg.left.no
        (paid_eval .literal (plusB Within.arg.right.left .literal ok))))).mono
      unfold allStepCost
      omega
    | true =>
      rw [e] at test ok
      simp only [ite_true,Bool.true_and] at ok ⊢
      let cell := paid (.bit true) (g l).work
      let sub := push cell allStep env
      have arg := idx 1 args (env:=sub) rfl
      have self : Within (.snd .outer) sub (.pair allBody ρ) 4 := Within.outer.right
      have recd := self.app (arg.left.mk arg.right.right) (ih hx (by omega))
      let out := push (paid (.bit (xs.all P)) (all g xs).work) allTail sub
      have subtotal := plusB (idx 1 cell (env:=out) rfl).right.left Within.arg.right.left
        (show (g l).work+(all g xs).work≤B by omega)
      have bill := plusB subtotal .literal ok
      apply (Within.arg.right.yes (Within.lam.app test (Within.arg.left.yes
        (Within.lam.app recd (paid_eval Within.arg.left bill))))).mono
      unfold allStepCost
      omega

def allCode (n p : T) := walk allBody (.lam p) (finList n)
def allCost (n B C : ℕ) := finCost n+(n+1)*allStepCost B C+4

theorem all_counted
    (each : ∀ l,Within p (push (num l.val) p ρ) (paid (.bit (g l).value) (g l).work) C)
    (ok : (all g (List.finRange n)).work≤B)
    (en : Within q ρ (num n) i) :
    Within (allCode q p) ρ (paid (.bit ((List.finRange n).all P)) (all g (List.finRange n)).work)
      (i+allCost n B C) := by
  obtain ⟨x,ex,hx⟩ := fin_list en
  have ev := all_body each hx ok ρ
  conv at ev => arg 4; rw [List.length_finRange]
  exact (Within.lam.app (Within.lam.mk ex) ev).mono (by unfold allCost; omega)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.all_counted
