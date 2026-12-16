module

public import BitYLastRecord
public import BitYScalarAdapter
public import BitYScalarShared

@[expose] public section

/-! The public continuation sees the accepted leading scalar and
the chronological scalar rows in their original capture positions. -/
namespace BitYLast.Record
open BitXCode BitYBackend Filter
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
variable {k N : ℕ}

theorem start_size (z : Record k N) : z.s.size ≤ N.size+3 := by
  let q := z.q
  let _ := q.nz
  exact BitYScalar.shared_size (N:=N)
    (KalaiBinaryClassCursor.accepted q.rh q.grh N
      (BitPrivateCachedOutput.drawLimits N (BitPrivateInitializedSlot.raw k N)))
    (fun _ => BitPrivatePaidScreen.mount q.D (table q) q.rh q.grh (NeZero.pos N))
    (BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N q.n q.m (table q)))
    (BitPrivateInitializedSlot.raw k N) q.bits
    (out:=(z.s,.returned z.obs z.kept .rows z.xs)) (congrArg Prod.fst z.vis.1)

theorem start_rate {k : ℕ} (late : 15≤k) :
    Rate (X:=Record k) 0 (fun _ z => z.s.size) := by
  clear late
  exact (Rate.bits.add (Rate.c 3)).mono (Eventually.of_forall fun _ z=>start_size z)

theorem arguments (z : Record k N) (v : T) :
    let e := lastEnv z.stage.r v z.stage.ρ
    BitYSetup.get e 11 = num z.s ∧ BitYScalar.RScalarRows N z.xs (BitYSetup.get e 6) :=
  ⟨rfl,z.vis.2.1.2.2.2.2.1⟩

end BitYLast.Record
#print axioms BitYLast.Record.start_rate
#print axioms BitYLast.Record.arguments
