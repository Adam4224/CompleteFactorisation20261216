module

public import BitYFinalPair
public import BitYReconstructRowsMount

@[expose] public section

/-! The seven argument projections cost only a fixed number of visits.
Failure and early factor outcomes have the same paired result shape. -/
noncomputable section
namespace BitYLast.Backend
open BitXCode BitYCost BitYSeedBuild
open BitXCode (index)
open BitYSetup (get)
open BitYSparseCode (idx push)
open BitYPre (add_apply mul_apply)
open BitYBackend (Rate Cost Final)
open BitYScalar (priorCharge total scalarAllowance)
open LiteralSelectedRows (absolute)
open BitPrivateInitializedSlot (raw)
open Filter
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
variable {k N : ℕ} {ρ u t ids : T}
open BitYFlagPhysical (price)
open BitYReconstruct (runTree outcomeTree)
open BitYReconstruct.Rows (applySeven runRowsCode)
open BitYReconstructArchive (Valid)

def RowsInstalled := YPrograms.code.BitPublicBackendClock.runRows = runRowsCode

def RowsRun (z : Final k N) (C b : ℕ) :=
  ∀ {M D K A R F I r f ids ρ : T} {i j l m u p h : ℕ},
    Valid z.call.archive r → RL (RIndex z.call.archive) z.call.ids ids → BitYFlag.Ready z.call.F f C →
    Within M ρ (num N) i → Within D ρ (num (raw k N)) j → Within K ρ (num N.size) l →
    Within A ρ (num 0) m → Within R ρ r u → Within F ρ f p → Within I ρ ids h →
    Within (applySeven runRowsCode M D K A R F I) ρ
      (runTree (outcomeTree (residue N)) (outcome z))
      (i+j+l+m+u+p+h+b*((outcome z).2+1))

theorem paired_tree (o : MainInternalChildLoop.Outcome N (ZMod N)) :
    ∃ tag u, outcomeTree (residue N) o = T.pair tag u := by cases o <;> exact ⟨_,_,rfl⟩

theorem rows_paid (installed : RowsInstalled) (q : Record k N) (z : Final k N) {b : ℕ}
    (run : RowsRun z (price k N q.stage.v.n q.stage.v.m) b) :
    RowsPaid q z (b+100) := by
  intro y env ready log pivots ids hi
  let s := q.stage
  let e := lastEnv s.r y.left.left s.ρ
  let g := push ids remaining (input k N e)
  let ar := T.pair (get e 4) (.pair (get e 1) .nil)
  have valid : Valid z.call.archive ar := ⟨log,pivots⟩
  have h := run valid hi ready (idx 10 (num N) (env:=g) rfl)
    (idx 9 (num (raw k N)) rfl) (idx 8 (num N.size) rfl) (idx 6 (num 0) rfl)
    (idx 5 ar rfl) (idx 4 (get e 2) rfl) (idx 0 ids rfl)
  obtain ⟨tag,u,eq⟩ := paired_tree (outcome z).1
  unfold runTree at h
  rw [eq] at h
  unfold runPublic
  rw [show YPrograms.code.BitPublicBackendClock.runRows=runRowsCode from installed]
  have p := Nat.mul_le_mul_left b (Nat.add_le_add_right (bound_outcome z) 1)
  refine ⟨tag,u,_,h.mono ?_⟩
  rw [Nat.add_mul b]
  omega

theorem rows_installed : RowsInstalled := rfl

theorem scalar_installed : ScalarInstalled := rfl

end BitYLast.Backend
#print axioms BitYLast.Backend.rows_installed
#print axioms BitYLast.Backend.scalar_installed
#print axioms BitYLast.Backend.rows_paid
