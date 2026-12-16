module

public import BitYLocalSearch

@[expose] public section

/-! Common compiled shape of a natural recursion with one trailing
parameter. A delay hands the step a closure on the previous counter.
The recursive call can change the trailing argument. -/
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

namespace Rec
open BitYCarried (ReadEntry)

def prev (r : T) := (T.arg.app T.nil.literal).lam.app r

def body (lo hi : T) :=
  (((((((BitYChoices.natCases.app (index 3)).app ((index 1).app (index 2))).app
    (((index 1).app (index 0)).app (index 3)).lam).lam.lam.lam.lam.app (index 2)).app
    (index 0)).app lo.lam.lam).app hi.lam.lam.lam).app (index 1)

def useAt (a b : T) := (((BitYDelayed.call smaller).lam.lam.app a).app b)
def fn (lo hi env : T) := T.pair (body lo hi).lam.lam env
def state (lo hi env : T) (m : ℕ) (r x : T) :=
  put [num m,r,x] (curry 3 (body lo hi)) env
def first (lo hi env x : T) := put [x,.nil] (curry 2 lo) (state lo hi env 0 .nil x)
def next (lo hi env : T) (m : ℕ) (r x : T) :=
  put [num m,x,r] (curry 3 hi) (state lo hi env (m+1) r x)

variable {lo hi env : T}

theorem zero (h : Within lo (first lo hi env x) y i) :
    ReadEntry (delay smaller (num 0) (fn lo hi env) η) x y (i+300) := by
  have a := within_eval% (body lo hi) at (state lo hi env 0 .nil x) using [h]
  have v := head (BitYDelayCost.stop smaller (fn lo hi env) η)
    (Call.body Within.lam) (Call.body Within.lam)
  exact ⟨_,_,_,v,Call.body a,by omega⟩

theorem succ
    (h : Within hi (next lo hi env m (delay smaller (num m) (fn lo hi env) η) x) y i) :
    ReadEntry (delay smaller (num (m+1)) (fn lo hi env) η) x y (i+30*(m+1).size+400) := by
  let r := delay smaller (num m) (fn lo hi env) η
  have a := within_eval% (body lo hi) at (state lo hi env (m+1) r x) using [h,@BitYReaders.successor]
  have v := head (BitYDelayCost.number m (fn lo hi env) η)
    (Call.body Within.lam) (Call.body Within.lam)
  exact ⟨_,_,_,v,Call.body a,by omega⟩

theorem mono (h : ReadEntry r x y i) (le : i ≤ j) : ReadEntry r x y j := by
  obtain ⟨_,_,_,a,b,q⟩ := h
  exact ⟨_,_,_,a,b,by omega⟩

theorem previous (h : ReadEntry r x y K)
    {a b ρ : T} {i j : ℕ} (u : Within a ρ r i) (v : Within b ρ x j) :
    Within ((prev a).app b) ρ y (i+j+K+10) := by
  obtain ⟨_,_,_,p,q,l⟩ := h
  exact (q.run (Within.app .lam u (p.run .arg .literal)) v).mono (by omega)

theorem start (h : ReadEntry (delay smaller z g (closure smaller z ρ)) x y K)
    {a b c : T} {i j k : ℕ} (u : Within a ρ z i) (v : Within b ρ g j) (t : Within c ρ x k) :
    Within ((Rec.useAt a b).app c) ρ y (i+j+k+K+20) := by
  obtain ⟨_,_,_,p,q,l⟩ := h
  exact (q.run (enter p u v) t).mono (by omega)

end Rec
end BitYLocal
#print axioms BitYLocal.Rec.succ
#print axioms BitYLocal.Rec.start
