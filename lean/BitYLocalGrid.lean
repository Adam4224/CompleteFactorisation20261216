module

public import BitYLocalOption

@[expose] public section

/-! finProdFinEquiv.symm as installed. The inverse projects by
division and remainder, each charged once per selected index. -/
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

def Grid (W n m : ℕ) (v : T) : Prop :=
  ∀ i < n*m, Call v.left (num i) (.pair (num (i/m)) (num (i%m))) (2*unitCost W+180)

namespace Grid

noncomputable def project (op : T) :=
  (((op.app T.arg).app T.outer.fst).lam.lam.app (index 1)).app (index 0)
noncomputable def back := (pairCode.app (project divCode)).app (project modCode)
noncomputable def convert :=
  ((index 0).snd.fst.lam.app (index 0)).mk (((index 0).fst.lam.app (index 0)).mk
    (T.nil.literal.mk (T.nil.literal.mk T.nil.literal)))
noncomputable def code (x y : T) := convert.lam.app ((YPrograms.code.finProdFinEquiv.app x).app y)
noncomputable def cap (n m : ℕ) (ρ : T) := put [num n,num m] YPrograms.code.finProdFinEquiv ρ

theorem divide (h : i.size ≤ window W) (p1 : Spot ρ 1 (num m)) (p0 : Spot ρ 0 (num i)) :
    Within (project divCode) ρ (num (i/m)) (unitCost W+40) := by
  let z := (divCode.app T.arg).app T.outer.fst
  let e := put [num m,num i] z.lam.lam ρ
  have d := nDiv h (idx 0 (num i) (env:=e) rfl) (idx 1 (num m) (env:=e) rfl)
  exact (Within.app (.app .lam p1.atIndex .lam) p0.atIndex d).mono (by omega)

theorem remainder (h : i.size ≤ window W) (p1 : Spot ρ 1 (num m)) (p0 : Spot ρ 0 (num i)) :
    Within (project modCode) ρ (num (i%m)) (unitCost W+40) := by
  let z := (modCode.app T.arg).app T.outer.fst
  let e := put [num m,num i] z.lam.lam ρ
  have d := nMod h (idx 0 (num i) (env:=e) rfl) (idx 1 (num m) (env:=e) rfl)
  exact (Within.app (.app .lam p1.atIndex .lam) p0.atIndex d).mono (by omega)

theorem run (hn : n.size ≤ W) (hm : m ≤ 2)
    (u : Within x ρ (num n) i) (v : Within y ρ (num m) j) :
    ∃ a, Within (code x y) ρ a (i+j+100) ∧ Grid W n m a := by
  have q := within_eval% (code x y) at ρ using [u,v]
  refine ⟨_,q.mono (by omega),?_⟩
  intro k hk
  have sm := (size_self m).trans hm
  have h := ((Nat.size_le_size hk.le).trans (BitYArithmetic.size_mul n m)).trans
    (by unfold window; omega : _ ≤ window W)
  let e := push (num k) back (cap n m ρ)
  have d := divide (m:=m) (ρ:=e) h rfl rfl
  have r := remainder (m:=m) (ρ:=e) h rfl rfl
  exact Call.body ((pair d r).mono (by omega))

end Grid
end BitYLocal
#print axioms BitYLocal.Grid.run
