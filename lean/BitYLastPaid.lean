module

public import BitYLastRecord

@[expose] public section

/-! Dispatch the real capture result. Every halt is covered,
including a retained log which fails validation. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYResume (Request)
open BitYSetup (get)
open ReachedEveryProbeTable (caps)
open BitYBackend (Rate)
open BitYDispatch (ceiling)
open Filter
variable {k N : ℕ} (q : Request k N)

def quota := letI := q.nz; (caps q.D q.out).rows

theorem quota_rate (late : 15≤k) :
    Rate (LateAuxiliarySchedule.base k) (fun N (x : Request k N)=>quota x) := by
  refine ⟨(by norm_num : (0:ℝ)≤95/100).trans (LateAuxiliarySchedule.baseRange
    (by omega : 12≤k)).1,fun η hp=>?_⟩
  filter_upwards [BitYSparse.row_quota late hp] with N h
  intro x
  let _ := x.nz
  exact (h _ _ x.dn x.dm x.D x.out).1

theorem all_exits {B : ℕ} (run : ∀ z : Record k N,z.stage.Reads B) :
    After q (overhead k N (quota q)+B) := by
  let _ := q.nz
  intro s v outcome w vis
  let t := tailEnv q s v
  have hN : get (.pair v t) 12=num N := rfl
  have hk : get (.pair v t) 13=num k := rfl
  change Output (whole test reading (launch go) result) (.pair v t) (.bits w) _
  have ret := vis.1
  have shape := vis.2.1
  have cap := bounded (N:=N)
    (KalaiBinaryClassCursor.accepted q.rh q.grh N
      (BitPrivateCachedOutput.drawLimits N (BitPrivateInitializedSlot.raw k N)))
    (fun _ => BitPrivatePaidScreen.mount q.D (table q) q.rh q.grh (NeZero.pos N))
    (BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N q.n q.m (table q)))
    (BitPrivateInitializedSlot.raw k N) q.bits (s,outcome) (congrArg Prod.fst ret)
  unfold overhead
  cases outcome with
  | factor d tested =>
    have le : d≤N := cap
    obtain ⟨x,a⟩ := Project.found (a:=reading) (b:=launch go) (c:=result) (w:=.bits w) (l:=d)
      hN shape.1 shape.2.1
    have bound := Nat.size_le_size le
    exact .inr ⟨x,_,a.mono (by unfold checkPrice; omega)⟩
  | exhausted tested =>
    exact .inr ⟨_,_,(Project.exhausted shape.1).mono (by omega)⟩
  | returned obs kept halt xs =>
    have le := kept_bound q.D q.out q.rh q.grh (table q) (known q) (NeZero.pos N) q.bits
      (shared:=s) (obs:=obs) (kept:=kept) (scalars:=xs) (halt:=halt) (congrArg Prod.fst ret)
    have lim : fee k N kept.length ≤ fee k N (quota q) := fee_mono le
    have e : v.left=.tag 2 := shape.1
    have rep : BitYPublic.RKept kept v.right.right.left := shape.2.2.1
    have init := prep hk hN (positions q s v) rep
    cases halt with
    | rows =>
      apply Output.mono (i:=fee k N kept.length+B+3000) _ (by omega)
      apply read_rows hk hN e shape.2.2.2.1.1 rep
      intro log eq hx
      exact run ⟨q,s,v,obs,kept,xs,w,log,vis,eq,hx⟩
    | exhaustion reason =>
      obtain ⟨_,f⟩ := init
      exact .inr ⟨_,_,(Project.halt1 e shape.2.2.2.1.1 f).mono (by omega)⟩
    | invalidNorm =>
      obtain ⟨_,f⟩ := init
      exact .inr ⟨_,_,(Project.halt2 e shape.2.2.2.1.1 f).mono (by omega)⟩
    | factor d =>
      obtain ⟨_,f⟩ := init
      exact .inr ⟨_,_,(Project.halt3 e shape.2.2.2.1.1 f).mono (by omega)⟩

end
end BitYLast
#print axioms BitYLast.all_exits
