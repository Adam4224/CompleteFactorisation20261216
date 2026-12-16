module

public import BitYSparseScan

@[expose] public section

/-! Determining the degree scans the entire tail, with a packed zero
test only while no higher nonzero coefficient has been found. -/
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
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
variable {a b : Tape w} {W : ℕ}

def ordinal : Option ℕ→T
  | none => .nil
  | some d => .pair (num d) .nil

theorem degree_up (d : Packed w) (a : Tape w) (e : (degree a).value=some n) :
    (degree (d::a)).value=some (n+1) ∧
    (degree (d::a)).work=(degree a).work+3 := by
  rw [degree]
  split
  · rename_i h
    rw [e] at h
    cases h
    exact ⟨rfl,rfl⟩
  · rename_i h
    rw [e] at h
    contradiction

theorem degree_down (d : Packed w) (a : Tape w) (e : (degree a).value=none) :
    (degree (d::a)).value=(if (zero d).value then none else some 0) ∧
    (degree (d::a)).work=(degree a).work+(zero d).work+3 := by
  rw [degree]
  split
  · rename_i h
    rw [e] at h
    contradiction
  · exact ⟨rfl,rfl⟩

theorem degree_le (a : Tape w) (e : (degree a).value=some n) : n+1≤(degree a).work := by
  induction a generalizing n with
  | nil => change none=some n at e; contradiction
  | cons d a ih =>
    cases h : (degree a).value with
    | none =>
      rw [(degree_down d a h).1] at e
      rw [(degree_down d a h).2]
      split at e <;> cases e
      omega
    | some l =>
      rw [(degree_up d a h).1] at e
      rw [(degree_up d a h).2]
      cases e
      have := ih h
      omega

def degOut : T :=
  receipt (.branch (.fst .arg) (.mk (lit 0) (lit 0)) (lit 0))
    (plus (plus (fee (index 1)) (fee .arg)) (lit 3))
def degStep : T :=
  .branch (.fst .arg)
    (.app (.lam degOut) (zeroCode (.fst (index 1)) (.fst (.snd (index 1)))))
    (receipt (.mk (inc (.fst (.fst .arg))) (lit 0)) (plus (fee .arg) (lit 3)))
def degBody : T :=
  .branch (.snd .arg) (receipt (lit 0) (lit 1))
    (.app (.lam degStep) (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))

theorem deg_body (ha : TapeRep w a x) (ok : (degree a).work≤B) (ρ : T) :
    Within degBody (push (.pair (num w) x) degBody ρ)
      (paid (ordinal (degree a).value) (degree a).work) ((degree a).work*unitTime w B) := by
  induction a generalizing x with
  | nil =>
    change x=.nil at ha
    subst x
    apply (Within.arg.right.no (paid_eval .literal .literal)).mono
    change _ ≤ 1*unitTime w B
    unfold unitTime
    omega
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    let args := T.pair (num w) (.pair u x)
    let env := push args degBody ρ
    cases eq : (degree a).value with
    | some l =>
      rw [(degree_up d a eq).2] at ok ⊢
      rw [(degree_up d a eq).1]
      have recd := (Within.self (x:=args)).app (Within.arg.left.mk Within.arg.right.right)
        (ih hx (by omega))
      rw [eq] at recd
      have bound := (degree_le a eq).trans (show (degree a).work≤B by omega)
      apply (Within.arg.right.yes (Within.lam.app recd (Within.arg.left.yes
        (paid_eval ((inc_eval Within.arg.left.left bound).mk .literal)
          (plusB Within.arg.right.left .literal ok))))).mono
      simp only [Nat.add_mul _ _ (unitTime w B)]
      unfold unitTime
      omega
    | none =>
      rw [(degree_down d a eq).2] at ok ⊢
      rw [(degree_down d a eq).1]
      have recd := (Within.self (x:=args)).app (Within.arg.left.mk Within.arg.right.right)
        (ih hx (by omega))
      rw [eq] at recd
      let result := paid .nil (degree a).work
      let sub := push result degStep env
      have arg := idx 1 args (env:=sub) rfl
      have test := zero_counted hu arg.left arg.right.left
      let out := push (paid (.bit (zero d).value) (zero d).work) degOut sub
      have prev := idx 1 result (env:=out) rfl
      have bill := plusB (plusB prev.right.left Within.arg.right.left
        (show (degree a).work+(zero d).work≤B by omega)) .literal ok
      have val (b : Bool) (ρ : T) :
          Within (.branch (.fst .arg) (.mk (lit 0) (lit 0)) (lit 0))
            (push (paid (.bit b) (zero d).work) degOut ρ)
            (ordinal (if b then none else some 0)) 7 := by
        cases b
        · exact Within.arg.left.no (Within.literal.mk .literal)
        · exact (Within.arg.left.yes .literal).mono (by decide)
      apply (Within.arg.right.yes (Within.lam.app recd (Within.arg.left.no
        (Within.lam.app test (paid_eval (val _ sub) bill))))).mono
      simp only [Nat.add_mul _ _ (unitTime w B)]
      unfold unitTime
      omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.deg_body
