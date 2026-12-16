module

public import BitYLastControl
public import BitYResumeRequest
public import BitYPublicPlanRate

@[expose] public section

/-! The last private entry frame. The bound counts raw, initialization
of the draw and caps, and a single call of the real private loop. The
screen is a closure, so it is charged only inside that loop. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Private
open BitYResume (Request capture)
open BitYSetup (metadata)
open BitPrivateInitializedSlot (raw)
open BitYPublic.Plan (rawCost raw_run)

noncomputable def screen :=
  ((((((((((YPrograms.code.BitPrivatePaidScreen.mount.app (index 13)).app (index 12)).app (index
    11)).app (index 10)).app T.nil.literal).app (index 8)).app (index 7)).app T.nil.literal).app
    T.nil.literal).app T.nil.literal)
noncomputable def caps :=
  (((YPrograms.code.BitPrivateInitializedSlot.caps.app (index 11)).app (index 10)).app
    (((((YPrograms.code.BitPrivateInitializedSlot.columns.app (index 11)).app (index 10)).app (index
    9)).app (index 8)).app (index 5)))
noncomputable def draw :=
  ((((YPrograms.code.KalaiBinaryClassCursor.accepted.app T.nil.literal).app T.nil.literal).app
    (index 9)).app ((YPrograms.code.BitPrivateCachedOutput.drawLimits.app (index 9)).app (index
    0)))
noncomputable def run :=
  ((((((YPrograms.code.BitPrivateCapture.run.app (index 12)).app T.nil.literal).app (index 2)).app
    (index 0)).app (index 1)).app (index 3))

noncomputable def third := T.app (.lam run) (.lam screen)
noncomputable def second := T.app (.lam third) caps
noncomputable def first := T.app (.lam second) draw
noncomputable def entry :=
  T.app (.lam first) ((YPrograms.code.BitPrivateInitializedSlot.raw.app (index 9)).app (index 8))

theorem installed : YPrograms.code.BitPrivatePaidPublic.capture = curry 10 entry := rfl

variable {k N i j l : ℕ} (q : Request k N) {x y z : T}

noncomputable def input :=
  put [num k,num N,num q.n,num q.m,.nil,q.g,.pair metadata q.payload,.nil,.nil,.nil]
    (curry 10 entry) q.entry
noncomputable def loaded := push (num (raw k N)) first (input q)
noncomputable def configured (x : T) := push x second (loaded q)
noncomputable def opened (x y : T) := push y third (configured q x)
noncomputable def loopEnv (x y : T) := push (.pair screen (opened q x y)) run (opened q x y)

def Work (B : ℕ) :=
  ∃ x y z i j l, Within draw (loaded q) x i ∧ Within caps (configured q x) y j ∧
    BitYLast.WithinCall run (loopEnv q x y) (.bits q.bits) z l ∧ i+j+l≤B

theorem enter {B : ℕ} (h : Work q B) :
    ∃ z, Within capture q.entry z (B+rawCost k N+500) := by
  obtain ⟨x,y,z,i,j,l,d,c,⟨f,a,b,t,u,le⟩,lim⟩ := h
  have p := raw_run (idx 9 (num k) (env:=input q) rfl) (idx 8 (num N) (env:=input q) rfl)
  have r : Within entry (input q) f (i+j+a+rawCost k N+100) :=
    (Within.app .lam p (.app .lam d (.app .lam c (.app .lam .lam t)))).mono (by omega)
  have k₀ := idx 13 (num k) (env:=q.entry) rfl
  have N₀ := idx 12 (num N) (env:=q.entry) rfl
  have n := idx 11 (num q.n) (env:=q.entry) rfl
  have m := idx 10 (num q.m) (env:=q.entry) rfl
  have g := idx 8 q.g (env:=q.entry) rfl
  have tab := idx 4 (.pair metadata q.payload) (env:=q.entry) rfl
  have w := idx 0 (.bits q.bits) (env:=q.entry) rfl
  unfold capture
  rw [installed]
  exact ⟨z,(u.run (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
    .lam k₀ .lam) N₀ .lam) n .lam) m .lam) .literal .lam) g .lam) tab .lam)
    .literal .lam) .literal .lam) .literal r) w).mono (by omega)⟩

end Private
end
end BitYLast
#print axioms BitYLast.Private.enter
