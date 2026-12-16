module

public import BitYLastCriteria
public import BitYScalarBound
public import BitYHandleStage

@[expose] public section

/-! Pair the archive pass with the conditional scalar pass at precisely
the same reached public reply. Neither branch needs a chosen worst case. -/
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
open BitYFlag (RPivots Ready)
open BitYFlagPhysical (price)
open BitYPublic (RRows)
open BitPublicPaidTerminal (numericalRows)

abbrev Events (k N : ℕ) := Record k N × Final k N

def RowsPaid (q : Record k N) (z : Final k N) (a : ℕ) :=
  ∀ y : T,
    let e := lastEnv q.stage.r y.left.left q.stage.ρ
    Ready z.call.F (get e 2) (price k N q.stage.v.n q.stage.v.m) →
    RRows (raw k N) z.call.archive.privateRows (get e 4) →
    RPivots N.size z.call.archive.pivotRows (get e 1) →
    ∀ ids, RL (RIndex z.call.archive) z.call.ids ids →
      ∃ tag u w, Within runPublic (push ids remaining (frame q.stage y)) (.pair (.pair tag u) w)
        (a*(budget z+1))

theorem paired (late : 15≤k) (scalarOK : ScalarInstalled)
    {a : Cost (Events k)} (rate : Rate 0 a)
    (paid : ∀ᶠ N : ℕ in atTop, ∀ q z, RowsPaid (k:=k) (N:=N) q z (a N (q,z))) :
    FinalCosts k := by
  obtain ⟨b,rb,hb⟩ := BitYScalar.uniform_rate (Y:=Record k) rate
  obtain ⟨c,rc,hc⟩ := scalar_bound scalarOK late
  refine ⟨_,rb.add rc,?_⟩
  filter_upwards [hb,hc,paid,retains late] with N eb ec run keep
  intro q y ev rep f qs p tail eq z start rows bits ar family ids hi
  let _ := q.stage.v.nz
  have pr : z.call.archive.privateRows=numericalRows k N q.stage.v.log := by rw [ar]; rfl
  have hit : ∃ t,source q.stage.v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t) :=
    ⟨tail,by rw [family,ar,bits]; exact eq⟩
  obtain ⟨ready,log,pivots⟩ := handles (s:=q.stage) z (keep q.stage) ev rep hit pr
  obtain ⟨tag,u,w,h⟩ := run q z y ready log pivots ids hi
  refine ⟨⟨tag,u,w,h.mono (Nat.mul_le_mul_right _ ((eb (q,z)).trans (Nat.le_add_right _ _)))⟩,?_⟩
  intro v got out r eval t ht
  obtain ⟨result,work⟩ := ec q y z start rows ids hi v got out r eval t ht
  exact ⟨result,work.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

end BitYLast.Backend
#print axioms BitYLast.Backend.paired
