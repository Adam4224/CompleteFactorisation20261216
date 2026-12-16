module

public import BitYSlotMounted
public import BitYGuardConvert

@[expose] public section

/-! The chronological step is evaluated once. A factor returns through
the existing finish continuation with the current index. Only the
accepted row invokes the screen. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7700000

noncomputable def participate := live.right.left.right.right.right.right
noncomputable def screenBody := participate.right.right.right
noncomputable def operation :=
  (((YPrograms.code.PrivateChronological.step.app (index 35)).app (index 13)).app
    ((YPrograms.code.PrivateCanonicalProduct.PairCode.ofAccepted.app
      (YPrograms.code.KalaiClassLaw.disc.app (index 35))).app (index 0)))

def found := (((index 5).app ((T.tag 0).literal.mk ((index 0).mk
  (((pairCode.app (index 7)).app T.nil.literal).mk T.nil.literal)))).app (T.arg.snd.lam.app (index 2)))

def choose (op success : T) :=
  (((((((selectTag (index 2).fst [((index 2).app (index 0)).lam.app (index 2).snd.fst,
    ((index 1).app (index 0)).lam.app (index 2).snd.fst]).lam.lam.lam.app (index 2)).app
    ((index 2).app (index 0)).lam).app ((index 1).app (index 0)).lam).lam.lam.lam.app op).app
    found.lam).app success.lam)

theorem present : participate = choose operation screenBody := rfl

def recoded (j : ℕ) (v : T) := T.pair (T.tag j) (.pair v .nil)
def factored (d b : T) := T.pair (T.tag 0) (.pair d (.pair (.pair b .nil) .nil))
variable {op ρ f w v b d y z p r : T} {i j K : ℕ}

theorem on_row (h : Within op ρ (recoded 1 r) i) (u : Within p (push r p ρ) y j) :
    Within (choose op p) ρ y (i+j+500) := by
  have c := within_eval% (choose op p) at ρ using [h,u]
  exact c.mono (by omega)

theorem on_factor (h : Within op ρ (recoded 0 d) i)
    (fn : Within (index 5) (push d found ρ) f 12)
    (count : Within (index 7) (push d found ρ) b 16)
    (word : Within (index 2) (push d found ρ) (.pair z w) 6)
    (go : Finish f (factored d b) w K) (p : T) :
    ∃ y, Within (choose op p) ρ y (i+K+650) := by
  obtain ⟨g,y,j,k,a,c,le⟩ := go
  have arg : Within ((T.tag 0).literal.mk ((index 0).mk
      (((pairCode.app (index 7)).app T.nil.literal).mk T.nil.literal)))
      (push d found ρ) (factored d b) 60 := by
    exact (Within.mk .literal (Within.arg.mk ((Within.app (.app .lam count .lam) .literal
      (Within.outer.left.mk Within.arg)).mk .literal))).mono (by decide)
  have tail := Within.app .lam word Within.arg.right
  have l : Within found (push d found ρ) y (K+120) :=
    (c.run (a.run fn arg) tail).mono (by omega)
  have t := within_eval% (choose op p) at ρ using [h,l]
  exact ⟨y,t.mono (by omega)⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.on_factor
#print axioms BitYSlotControl.on_row
