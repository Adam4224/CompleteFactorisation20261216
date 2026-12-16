module

public import BitYLastStage
public import BitYLastJoin
public import BitYLastFinal

@[expose] public section

/-! A public ticket is issued only after the installed capture
and slot validation both succeeded on this request. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYResume (Request)
open BitYFlagPublic (Visit)
open BitYSetup (metadata)
open BitIntegerProbeCursor (recordForm)
open BitYPublic (RRows)
open BitPublicFinalCursor (readSlotsWith)
open NativePhysicalPrepared (Returned)
open PrivateChronological (Row)
open PrivateWordProduct (Records)

variable {k N : ℕ}

noncomputable def tailEnv (q : Request k N) (s : ℕ) (v : T) := (base q (num s) v).right
noncomputable def closure (q : Request k N) (s : ℕ) (v : T) :=
  T.pair BitYResume.aux (q.fieldEnv (origin q (num s) v))

theorem positions (q : Request k N) (s : ℕ) (v : T) :
    Header k N q.n q.m q.g q.u (.pair metadata q.payload) (closure q s v)
      v.right.right.left (nextEnv go result v (tailEnv q s v)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Record (k N : ℕ) where
  q : Request k N
  s : ℕ
  v : T
  obs : List (ℕ×ℕ)
  kept : List (ℕ×Records)
  xs : List (ℕ×Row N)
  w : List Bool
  log : Returned (LatePrivateCutoffs.raw k N)
  vis : Visited q s v (.returned obs kept .rows xs) w
  read : let _ := q.nz; readSlotsWith k N kept=some log
  repr : RRows (LatePrivateCutoffs.raw k N) log v.right.right.left

namespace Record
variable (z : Record k N)

noncomputable def visit : Visit k N := by
  let q := z.q
  let _ := q.nz
  exact {
    n:=q.n, m:=q.m, dn:=q.dn, dm:=q.dm, D:=q.D, out:=q.out, a:=table q,
    known:=known q, rh:=q.rh, grh:=q.grh,
    forms:=BitDenseSeededWatchdog.auxForm q.D (recordForm q.p q.size),
    same:=BitDenseSeededWatchdog.auxForm_eq q.D _ q.same,
    log:=z.log,bits:=z.w,prev:=⟨NeZero.pos N,q.bits,z.s,z.obs,z.kept,z.xs,z.vis.1,z.read⟩ }

theorem prior : Prior z.visit z.s z.xs :=
  let _ := z.q.nz
  ⟨NeZero.pos N,z.q.bits,z.obs,z.kept,z.vis.1,z.read⟩

noncomputable def stage : Stage k N :=
  let q := z.q
  { v:=z.visit, d:=q.g, u:=q.u, b:=.pair metadata q.payload, g:=closure q z.s z.v,
    x:=z.v.right.right.left, r:=result, ρ:=nextEnv go result z.v (tailEnv q z.s z.v),
    head:=positions q z.s z.v, hd:=q.data, hc:=q.main, he:=q.other,
    aux:=q.tapes,hp:=q.fast,hb:=lookup q,hg:=q.forms _,hx:=z.repr }

end Record
end
end BitYLast
#print axioms BitYLast.Record.stage
