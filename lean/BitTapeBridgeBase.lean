module

public import BitTapeSupplyBlock
public import BitYPivotSchedule
public import BitYPublicPlanRate

@[expose] public section

/-! Extract the binary filtering base from the actual packet. This
is one evaluation before scanning the retained rows, independent of
the length of that scan. -/
noncomputable section
namespace BitTape.Bridge.Base
open BitXCode (T num)
open BitTape.Packing
open BitYCost (Call Within)
open BitYFeasible (Fast Small)
open BitYBackend (Rate)
open BitYPublic.Plan (mountCost mount_rate mount_run)
open BitAuxiliaryNumberSchedule (mount)
open BitTape.Compact (bin)
open TreeIO (tape width)
open Probe.Cache (Load packet data)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600

structure Request where
  k : ℕ
  N : ℕ
  xs : List Bool
  y : T

def ctx (r : Request) := T.pair (Probe.header r.k r.N r.xs) r.y
def w (r : Request) := mountCost r.k r.N+16

theorem writeBase : Emits (fun _=>.nil) ctx w (fun r=>bin (BitAuxiliaryNumberSchedule.mount r.k r.N).base) ctx := by
  apply Fast.pair _ (Fast.right (x:=fun _=>.nil) Fast.input)
  simp only [Compact.bin,Packing.Walk.cells_bits]
  let a := T.fst (.snd (.fst (.snd .arg)))
  let b := T.snd (.snd (.fst (.snd .arg)))
  let term := T.fst (.snd (.app (.app (BitYPublic.Plan.code BitYPublic.Plan.schedule) a) b))
  refine ⟨term,w,Small.scale,?_⟩
  intro r c
  let ρ := T.pair (.pair .nil (ctx r)) c
  have i : Within a ρ (num r.k) 6 := Within.arg.right.left.right.left
  have n : Within b ρ (num r.N) 6 := Within.arg.right.left.right.right
  obtain ⟨t,h,rel⟩ := mount_run i n
  have same : num (BitAuxiliaryNumberSchedule.mount r.k r.N).base = t.right.left := (show t.right.left = num (BitAuxiliaryNumberSchedule.mount r.k r.N).base from rel.2.1).symm
  change Within term ρ (num (BitAuxiliaryNumberSchedule.mount r.k r.N).base) (w r)
  rw [same]
  exact h.snd.fst.mono (show 6+6+mountCost r.k r.N+1+1 ≤ w r by unfold w;omega)

def block := Once.block writeBase.code
def room (k N : ℕ) := Supply.size k N + mountCost k N+N.size+17
def price (k N : ℕ) := Once.price writeBase.code (writeBase.fee (room k N))

variable {k N : ℕ}
theorem price_rate {X : ℕ→Type} (late : 15≤k) :
    Rate (X:=X) 0 (fun N _=>price k N) :=
  Once.price_rate _ (writeBase.fee_rate ((((Supply.size_rate late).add
    (mount_rate k)).add Rate.bits).add (.c 17)))

theorem run {r : Request} (h : width (ctx r) ≤ Supply.size r.k r.N)
    (b : (BitAuxiliaryNumberSchedule.mount r.k r.N).base ≤ r.N) :
    block.Exec (Once.bank (tape (ctx r)) [])
      (Once.bank (tape (ctx r)) (bin (BitAuxiliaryNumberSchedule.mount r.k r.N).base)) (price r.k r.N) := by
  apply Once.exec
  apply writeBase.step r
  · unfold room w;omega
  · rw [TreeIO.nil_width];unfold room;omega
  · unfold room;omega
  · unfold room;omega
  · rw [Compact.bin_len];have := Nat.size_le_size b;unfold room;omega

theorem ready (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, (BitAuxiliaryNumberSchedule.mount k N).base.size ≤ N.size ∧
      ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool),
        u.length ≤ Opening.limit k N →
        block.Exec (Once.bank (tape (packet l x u)) [])
          (Once.bank (tape (packet l x u)) (bin (BitAuxiliaryNumberSchedule.mount k N).base)) (price k N) := by
  filter_upwards [BitYPivot.parameters late,Probe.fields_small late] with N g fit
  refine ⟨Nat.size_le_size g.2.1,?_⟩
  intro nz l x u short
  exact run (r:=⟨k,N,u,data l x⟩) (Supply.ctx_size l x fit short) g.2.1

end BitTape.Bridge.Base
#print axioms BitTape.Bridge.Base.ready
#print axioms BitTape.Bridge.Base.price_rate
