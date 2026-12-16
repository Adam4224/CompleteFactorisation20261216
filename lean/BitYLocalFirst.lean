module

public import BitYLocalRec

@[expose] public section

/-! Find the first square equal to one. There is at most one delayed
request per level, with the comparison closure passed as data. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
open BitYPre (residueBasicCost mod_eq_body)
open BitYCarried (ReadEntry)
open KalaiTonelli (squareIndex)

def comparator (p : ℕ) (ρ : T) := T.pair zmodEqCode.right.right (push (num p) zmodEqCode.right ρ)

theorem compare (pos : 0<p) (hp : p.size ≤ window W)
    {a b : ZMod p} {P X Y η ρ : T} {i j k : ℕ}
    (h : Within P ρ (comparator p η) i) (u : Within X ρ (residue p a) j)
    (v : Within Y ρ (residue p b) k) :
    Within (((P.app X).app Y)) ρ (.bit (decide (a=b))) (i+j+k+unitCost W) := by
  let e := put [num p,residue p a,residue p b] zmodEqCode η
  have q := mod_eq_body pos (idx 2 (num p) (env:=e) rfl)
    (idx 1 (residue p a) (env:=e) rfl) (idx 0 (residue p b) (env:=e) rfl)
  exact (Within.app (.app h u .lam) v q).mono (by have := basic_le hp; omega)

namespace First
noncomputable def increment := ((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app (index 2)).app ((index 0).app YPrograms.code.Unit.unit)).app ((index 2).app (index 0)).lam).lam.lam.lam.app (index 0)).app ((T.arg.mk T.nil.literal).lam.app ((index 2).app (index 0))).lam).app T.nil.literal.lam).lam.lam.app succCode)

noncomputable def test (i d : ℕ) := ((index i).app (index 1)).app (Euler.constOne (index d))
def found := (T.arg.mk T.nil.literal).lam.app (num 0).literal
noncomputable def lo := (test 5 37).branch T.nil.literal found
noncomputable def continueAt := (Rec.prev (index 0)).app (((getMul (index 38)).app (index 1)).app (index 1))
noncomputable def hi := (test 6 38).branch (increment.app continueAt) found
noncomputable def worker := curry 4 (Rec.body lo hi)
noncomputable def body := (Rec.useAt (index 1) (worker.app (index 2))).app (index 0)
noncomputable def code := curry 3 body

def value : Option ℕ → T
  | none => .nil
  | some n => .pair (num n) .nil

def tick (W : ℕ) := 5*unitCost W+1800
def cost (W n : ℕ) := (n+1)*tick W
def fee (W : ℕ) := cost W W+120

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) := by
  have c := Rate.c (X:=X)
  exact ((h.add (c 1)).left (((c 5).left (unit_rate h)).add (c 1800))).add (c 120)

theorem inc {s : Option ℕ} (bound : ∀ i, s = some i → i ≤ W)
    (h : Within x ρ (value s) k) :
    Within (increment.app x) ρ (value (s.map Nat.succ)) (k+15*W+400) := by
  cases s with
  | none =>
    have t := within_eval% (increment.app x) at ρ using [h]
    exact t.mono (by omega)
  | some i =>
    have hi := (size_self i).trans (bound i rfl)
    have succ {δ : T} : Within succBody (push (num i) succBody δ) (num (i+1)) (15*i.size+4) := BitYTrie.succ_counted δ i
    have t := within_eval% (increment.app x) at ρ using [h,@succ]
    exact t.mono (by omega)

variable [Fact p.Prime]

theorem limit (m : ℕ) (a : ZMod p) : ∀ i, squareIndex m a = some i → i ≤ m := by
  induction m generalizing a with
  | zero =>
    intro i h
    rw [squareIndex] at h
    split at h
    · cases h; omega
    · contradiction
  | succ m ih =>
    intro i h
    rw [squareIndex] at h
    split at h
    · cases h; omega
    · obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.succ_le_succ (ih _ _ hj)

theorem loop (hp : p.size ≤ W) (ctx : Spot ρ 32 (num p)) (eq : Spot ρ 0 (comparator p t))
    (η : T) (m : ℕ) (hm : m ≤ W) (a : ZMod p) :
    ReadEntry (delay smaller (num m) (Rec.fn lo hi ρ) η) (residue p a)
      (value (squareIndex m a)) (cost W m) := by
  have pos := (Fact.out : p.Prime).pos
  have cheap := unit_ge W
  induction m generalizing a with
  | zero =>
    let e := Rec.first lo hi ρ (residue p a)
    have u : Spot e 37 (num p) := ctx
    have v : Spot e 5 (comparator p t) := eq
    have test := compare pos (relax hp) v.atIndex (idx 1 (residue p a) (env:=e) rfl)
      (one pos u.atIndex)
    rw [squareIndex]
    split
    · rename_i h
      rw [decide_eq_true h] at test
      exact Rec.mono (Rec.zero (Within.yes test (Within.app .lam .literal (.mk .arg .literal))))
        (by simp [cost,tick]; omega)
    · rename_i h
      rw [decide_eq_false h] at test
      exact Rec.mono (Rec.zero (Within.no test .literal)) (by simp [cost,tick]; omega)
  | succ m ih =>
    let r := delay smaller (num m) (Rec.fn lo hi ρ) η
    let e := Rec.next lo hi ρ m r (residue p a)
    have u : Spot e 38 (num p) := ctx
    have v : Spot e 6 (comparator p t) := eq
    have z := idx 1 (residue p a) (env:=e) rfl
    have test := compare pos (relax hp) v.atIndex z (one pos u.atIndex)
    have sz := small hm
    rw [squareIndex]
    split
    · rename_i h
      rw [decide_eq_true h] at test
      exact Rec.mono (Rec.succ (Within.yes test (Within.app .lam .literal (.mk .arg .literal))))
        (by unfold cost; rw [Nat.succ_mul (m+1)]; unfold tick; omega)
    · rename_i h
      rw [decide_eq_false h] at test
      have mul := multiply pos (relax hp) u.atIndex z z
      have prev := Rec.previous (ih (by omega) (a*a)) (idx 0 r (env:=e) rfl) mul
      have next := inc (limit m (a*a)) prev
      exact Rec.mono (Rec.succ (Within.no test next)) (by
        unfold cost
        rw [Nat.succ_mul (m+1)]
        unfold tick
        unfold window at cheap sz
        omega)

theorem run (hp : p.size ≤ W) (ctx : Spot ρ 28 (num p)) (hm : m ≤ W)
    {a : ZMod p} {x y z t : T} {i j k : ℕ} (eq : Within z ρ (comparator p t) k)
    (u : Within x ρ (num m) i) (v : Within y ρ (residue p a) j) :
    Within (((code.app z).app x).app y) ρ (value (squareIndex m a)) (k+i+j+fee W) := by
  let e := put [comparator p t,num m,residue p a] code ρ
  let c := push (comparator p t) worker.right e
  have s : Spot c 32 (num p) := ctx
  have g : Spot c 0 (comparator p t) := rfl
  have h := loop hp s g (closure smaller (num m) e) m hm a
  have make : Within (worker.app (index 2)) e (Rec.fn lo hi c) 9 :=
    Within.app .lam (idx 2 (comparator p t) (env:=e) rfl) .lam
  have r := Rec.start h (idx 1 (num m) (env:=e) rfl) make (idx 0 (residue p a) (env:=e) rfl)
  have l := Nat.mul_le_mul_right (tick W) (show m+1≤W+1 by omega)
  exact (Within.app (.app (.app .lam eq .lam) u .lam) v r).mono (by unfold fee cost; omega)

end First
end BitYLocal
#print axioms BitYLocal.First.run
