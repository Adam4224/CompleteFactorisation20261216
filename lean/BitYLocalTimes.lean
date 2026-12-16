module

public import BitYLocalRec

@[expose] public section

/-! Delayed squaring inside the monomorphized Tonelli loop. The
modulus slot is captured twenty-nine lexical frames above this call. -/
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
open KalaiTonelli (squareTimes)
open BitYCarried (ReadEntry)
namespace Times

def lo := index 1
def hi := (Rec.prev (index 0)).app (((getMul (index 37)).app (index 1)).app (index 1))
def worker := curry 3 (Rec.body lo hi)
def body := (Rec.useAt (index 1) worker).app (index 0)
def code := curry 2 body

def tick (W : ℕ) := 3*unitCost W+900
def cost (W n : ℕ) := n*tick W+400
def fee (W : ℕ) := cost W W+100

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) := by
  have c := Rate.c (X:=X)
  exact ((h.left (((c 3).left (unit_rate h)).add (c 900))).add (c 400)).add (c 100)

variable [Fact p.Prime]

theorem loop (hp : p.size ≤ W) (ctx : Spot ρ 31 (num p)) (η : T)
    (m : ℕ) (hm : m ≤ W) (a : ZMod p) :
    ReadEntry (delay smaller (num m) (Rec.fn lo hi ρ) η) (residue p a)
      (residue p (squareTimes m a)) (cost W m) := by
  induction m generalizing a with
  | zero =>
    have r := idx 1 (residue p a) (env:=Rec.first lo hi ρ (residue p a)) rfl
    exact Rec.mono (Rec.zero r) (by simp [cost])
  | succ m ih =>
    let r := delay smaller (num m) (Rec.fn lo hi ρ) η
    let e := Rec.next lo hi ρ m r (residue p a)
    have u : Spot e 37 (num p) := ctx
    have z := idx 1 (residue p a) (env:=e) rfl
    have mul := multiply (Fact.out : p.Prime).pos (relax hp) u.atIndex z z
    have prev := Rec.previous (ih (by omega) (a*a)) (idx 0 r (env:=e) rfl) mul
    have q := unit_ge W
    have size := small hm
    exact Rec.mono (Rec.succ prev) (by unfold cost tick; rw [Nat.succ_mul m]; omega)

theorem run (hp : p.size ≤ W) (ctx : Spot ρ 29 (num p)) (hm : m ≤ W)
    {a : ZMod p} {x y : T} {i j : ℕ} (u : Within x ρ (num m) i)
    (v : Within y ρ (residue p a) j) :
    Within ((code.app x).app y) ρ (residue p (squareTimes m a)) (i+j+fee W) := by
  let e := put [num m,residue p a] code ρ
  have z : Spot e 31 (num p) := ctx
  have h := loop hp z (closure smaller (num m) e) m hm a
  have r := Rec.start h (idx 1 (num m) (env:=e) rfl) (Within.lam (p:=(Rec.body lo hi).lam.lam))
    (idx 0 (residue p a) (env:=e) rfl)
  have s := Nat.mul_le_mul_right (tick W) hm
  exact (Within.app (.app .lam u .lam) v r).mono (by unfold fee cost; omega)

end Times
end BitYLocal
#print axioms BitYLocal.Times.run
