module

public import BitYFilterResidue

@[expose] public section

noncomputable section
namespace BitYFilter
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
variable {x y ρ : T} {i j : ℕ}
variable {a b : Bool} {z a' : T}

noncomputable def andT (x y : T) :=
  (((T.outer.fst.lam.lam.app ((YPrograms.code.Bool.and.app (T.arg.lam.app (index 1))).app
    (T.arg.lam.app (index 0)))).app T.nil.literal).lam.lam.app x).app y

noncomputable def impT (x y : T) :=
  (((T.outer.fst.lam.lam.app (((dchooseCode.app (index 1)).app
    (T.arg.lam.app ((index 1).app T.nil.literal)).lam).app (T.bit true).literal.lam)).app
      T.nil.literal).lam.lam.app x).app y.lam

noncomputable def push (x p ρ : T) := T.pair x (.pair p ρ)
noncomputable def branchT (x y z : T) := ((dchooseCode.app x).app y.lam).app z.lam

theorem branch_yes (h : Within x ρ (.bit true) i) (u : Within y (push .nil y ρ) a' j) :
    Within (branchT x y z) ρ a' (i+j+40) := by
  have v := within_eval% (branchT x y z) at ρ using [h,u]
  exact v.mono (by omega)

theorem branch_no (h : Within x ρ (.bit false) i) (u : Within z (push .nil z ρ) a' j) :
    Within (branchT x y z) ρ a' (i+j+40) := by
  have v := within_eval% (branchT x y z) at ρ using [h,u]
  exact v.mono (by omega)

theorem and_run (h : Within x ρ (.bit a) i) (u : Within y ρ (.bit b) j) :
    Within (andT x y) ρ (.bit (a && b)) (i+j+120) := by
  cases a <;> (have v := within_eval% (andT x y) at ρ using [h,u]; exact v.mono (by omega))

theorem imp_run (h : Within x ρ (.bit a) i) (u : Within y (push .nil y ρ) (.bit b) j) :
    Within (impT x y) ρ (.bit (!a || b)) (i+j+120) := by
  cases a <;> (have v := within_eval% (impT x y) at ρ using [h,u]; exact v.mono (by omega))

end BitYFilter
#print axioms BitYFilter.imp_run
