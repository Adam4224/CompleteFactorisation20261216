module

public import BitYLocalOption

@[expose] public section

/-! The compiled two-candidate check uses a list filter. The
case splitter forces *both* occurrences of the recursive argument.
The bound below counts both calls and is used only at length two. -/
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
variable {x y z a v s g u f t ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Two
open KalaiBinaryRoots (children roots mem_roots)
open BitYCarried (vec append_run previous binary_bound)
variable {xs : List ℕ} {r : ℕ}
namespace Filter
noncomputable def body :=
  (((((((BitYChoices.listCases.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app
    (((index 2).app (index 1)).app (index 0)).lam.lam).lam.lam.lam.app (index 1)).app
    T.nil.literal.lam.lam).app
    (((((((((boolRecCode.app (index 1)).app (index 0)).app (index 2)).lam.lam.lam.app
      (index 2)).app ((index 0).app YPrograms.code.Unit.unit)).app
      ((index 1).app YPrograms.code.Unit.unit)).lam.lam.lam.app ((index 5).app (index 2))).app
      ((pairCode.app (index 3)).app ((T.arg.app T.nil.literal).lam.app (index 1))).lam).app
      ((T.arg.app T.nil.literal).lam.app (index 1)).lam).lam.lam.lam).app (index 0))
noncomputable def worker := curry 3 body
noncomputable def start :=
  ((BitYDelayed.call tail).lam.lam.app (index 0)).app (worker.app (index 1))
noncomputable def code := curry 2 start
noncomputable def fn (g ρ : T) := T.pair body.lam (push g worker.right ρ)
noncomputable def state (g ρ x r : T) := put [g,x,r] worker ρ

def fee (K : ℕ) : ℕ → ℕ
  | 0 => 300
  | n+1 => K+2*fee K n+600

theorem loop (test : ℕ → Bool) (ρ η : T)
    (h : ∀ r ∈ xs, Call g (num r) (.bit (test r)) K) :
    Call (delay tail (vec xs) (fn g ρ) η) .nil (vec (xs.filter test)) (fee K xs.length) := by
  induction xs with
  | nil =>
    have z := within_eval% body at (state g ρ .nil .nil) using []
    have s := head (BitYDelayCost.stop tail (fn g ρ) η) (Call.body Within.lam) (Call.body z)
    exact s.mono (by simp [fee])
  | cons r xs ih =>
    have u := h r (by simp)
    have v := ih (fun x hx => h x (by simp [hx]))
    let d := delay tail (vec xs) (fn g ρ) η
    let e := state g ρ (vec (r::xs)) d
    let branch := body.right.left.right.right
    let ctx := put [num r,vec xs,d] branch e
    have p5 := idx 5 g (env:=ctx) rfl
    have p2 := idx 2 (num r) (env:=ctx) rfl
    let yes := (pairCode.app (index 3)).app ((T.arg.app T.nil.literal).lam.app (index 1))
    let no := (T.arg.app T.nil.literal).lam.app (index 1)
    have pos (w : T) : Within yes (push w yes ctx) (vec (r :: xs.filter test))
        (fee K xs.length+60) :=
      (pair (idx 3 (num r) (env:=push w yes ctx) rfl)
        (previous v (idx 1 d (env:=push w yes ctx) rfl))).mono (by omega)
    have neg (w : T) : Within no (push w no ctx) (vec (xs.filter test)) (fee K xs.length+30) :=
      (previous v (idx 1 d (env:=push w no ctx) rfl)).mono (by omega)
    have a := BitYDelayCost.list (num r) (vec xs) (fn g ρ) η
    rw [List.length_cons,fee,List.filter_cons]
    cases b : test r with
    | false =>
      rw [b] at u
      have z := within_eval% body at e using [u.run p5 p2,pos,neg]
      exact (head a (Call.body Within.lam) (Call.body z)).mono (by omega)
    | true =>
      rw [b] at u
      have z := within_eval% body at e using [u.run p5 p2,pos,neg]
      exact (head a (Call.body Within.lam) (Call.body z)).mono (by omega)

theorem run (test : ℕ → Bool) (u : Within x ρ g i) (v : Within y ρ (vec xs) j)
    (h : ∀ r ∈ xs, Call g (num r) (.bit (test r)) K) :
    Within ((code.app x).app y) ρ (vec (xs.filter test)) (i+j+fee K xs.length+70) := by
  let e := put [g,vec xs] code ρ
  have z := loop test e (closure tail (vec xs) e) h
  have mk : Within (worker.app (index 1)) e (fn g e) 10 :=
    (Within.app .lam (idx 1 g (env:=e) rfl) .lam).mono (by decide)
  have a := BitYCarried.enter z (idx 0 (vec xs) (env:=e) rfl) mk
  exact (Within.app (.app .lam u .lam) v a).mono (by omega)

end Filter
end Two
end BitYLocal
#print axioms BitYLocal.Two.Filter.run
