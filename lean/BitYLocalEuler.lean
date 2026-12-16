module

public import BitYLocalFastPow

@[expose] public section

/-! Shared binary Euler tests for the nonresidue search, the unit
dispatcher and the checked Tonelli entry point. -/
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
open KalaiTonelli (fastPow)
namespace Euler

noncomputable def constOne (u : T) := (zmodNatCastBody .arg (.literal (num 1))).lam.app u
noncomputable def power (d : ℕ) (x : T) :=
  ((Power.code d).app x).app ((divCode.app (index d)).app (.literal (num 2)))
noncomputable def first (d : ℕ) (x : T) :=
  ((zmodEqCode.app (index d)).app (power d x)).app (constOne (index d))
noncomputable def second (d : ℕ) (x : T) :=
  ((zmodEqCode.app (index d)).app (power d x)).app
    ((getNeg (index d)).app (constOne (index d)))

def fee (W : ℕ) := Power.fee W+5*unitCost W+1000
theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) :=
  ((Power.fee_rate h).add ((Rate.c 5).left (unit_rate h))).add (Rate.c 1000)

variable [Fact p.Prime] {d : ℕ} {a z : ZMod p}

theorem exp (hp : p.size ≤ W) (hd : d≤40) (ctx : Spot ρ d (num p))
    (c : Within x ρ (residue p a) i) :
    Within (power d x) ρ (residue p (fastPow a (p/2)))
      (i+unitCost W+Power.fee W+85) := by
  have pos := (Fact.out : p.Prime).pos
  have u := nDiv (relax hp) ctx.atIndex (Within.literal (y:=num 2))
  exact (Power.run pos (relax hp) hd ctx ((divisor_size p 2).trans hp) c u).mono (by omega)

theorem test (hp : p.size ≤ W) (hd : d≤40) (ctx : Spot ρ d (num p))
    (c : Within x ρ (residue p a) i) :
    Within (first d x) ρ (.bit (decide (fastPow a (p/2)=1))) (i+fee W) := by
  have pos := (Fact.out : p.Prime).pos
  exact (equal pos (relax hp) ctx.atIndex (exp hp hd ctx c) (one pos ctx.atIndex)).mono
    (by unfold fee; omega)

theorem nonresidue (hp : p.size ≤ W) (hd : d≤40) (ctx : Spot ρ d (num p))
    (c : Within x ρ (residue p a) i) :
    Within (second d x) ρ (.bit (decide (fastPow a (p/2)= -1))) (i+fee W) := by
  have pos := (Fact.out : p.Prime).pos
  have v := negative pos (relax hp) ctx.atIndex (one pos ctx.atIndex)
  exact (equal pos (relax hp) ctx.atIndex (exp hp hd ctx c) v).mono (by unfold fee; omega)

noncomputable def good := YPrograms.code.KalaiTonelliSearch.goodDecidable
noncomputable def aux := curry 3 (second 2 (index 0))
theorem good_eq : good = curry 3 (((aux.app (index 2)).app (.literal .nil)).app (index 0)) := rfl

theorem decision (hp : p.size ≤ W) {a : ZMod p}
    {P A X ρ : T} {i j k : ℕ} (r : Within P ρ (num p) i) (s : Within A ρ .nil j)
    (c : Within X ρ (residue p a) k) :
    Within (((good.app P).app A).app X) ρ (.bit (decide (KalaiTonelliSearch.good a)))
      (i+j+k+fee W+40) := by
  let v := [num p,T.nil,residue p a]
  let e := put v good ρ
  let t := put v aux e
  have u := nonresidue hp (by decide : 2 ≤ 40) (ρ:=t) (by rfl) (idx 0 (residue p a) (env:=t) rfl)
  have x := idx 2 (num p) (env:=e) rfl
  have y := idx 0 (residue p a) (env:=e) rfl
  rw [good_eq]
  exact (Within.app (.app (.app .lam r .lam) s .lam) c
    (.app (.app (.app .lam x .lam) .literal .lam) y u)).mono (by omega)

end Euler
end BitYLocal
#print axioms BitYLocal.Euler.decision
