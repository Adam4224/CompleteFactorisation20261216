module

public import BitTapePrivateSourceWork
public import BitTapePrivateSourceChildBudget

@[expose] public section

/-! A depth-indexed allowance for suspended recursive requests. A child
may use the extra frame of stack space freed by the drop in rank. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open TreeIO (width state)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open BitYSource.Kids (read)
open FifthSourceIncidence (pointSlope)
open BitYSource.Kids (walk Branch)
open BitYSource.Rank (Request)
open FifthRecursiveSourceTransaction (Result)
open SmallFactorStreamedTrials (Input)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {N W U H P h m i j k : ℕ} {l : Bool} {f : Branch N} {r : Request N}
  {once : Input (Result N Unit)} {w t : List Bool} {o : Outcome N Word}

open BitYCost (Call)
variable {D key ctx : T} {B : Draw.Block Pair.Port} {R A C n : ℕ}

def stack (W H : ℕ) := (4*continuationWidth W W+1)*H+1
def fee (D : T) (N W H : ℕ) := localFee D (envelope N W (stack W H))

def Layer (D : T) (B : Draw.Block Pair.Port) (N W H P h : ℕ)
    (key : T) (src : Input (Outcome N Word)) (n : ℕ) : Prop :=
  width key≤ W ∧ ∀ {w t : List Bool} {o : Outcome N Word}, src w=some (o,t) →
    width (outTree o)≤ output N P h ∧ ∀ K, width K≤ stack W (H-h) →
      Run D B (requestState key K) (returnState (outTree o) K) w t n

theorem stack_mono {a b : ℕ} (h : a≤ b) : stack W a ≤ stack W b :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem Layer.raise {src : Input (Outcome N Word)} (a : Layer D B N W H P h key src n)
    (u : h≤ i) (v : n≤ j) : Layer D B N W H P i key src j := by
  refine ⟨a.1,?_⟩
  intro w t o eq
  obtain ⟨s,m⟩ := a.2 eq
  exact ⟨s.trans (output_mono u),fun K g=>(m K (g.trans (stack_mono (by omega)))).mono v⟩

def ChildLayer (D : T) (B : Draw.Block Pair.Port) (N W H P h : ℕ)
    (ctx : T) (f : Branch N) (U : ℕ) :=
  ∀ (q : ℕ) (s : ZMod q), q.Prime → q.size≤3*N.size+1 →
    Layer D B N W H P h (childRequest ctx q s) (f q s) U

theorem ChildLayer.out (a : ChildLayer D B N W H P h ctx f U) :
    Outputs f (output N P h) := by
  intro q s p b w t o hit
  exact ((a q s p b).2 hit).1

theorem TrialPaid.increase {V : ℕ} (a : TrialPaid B ctx r l once R A C P) (bound : P≤ V) :
    TrialPaid B ctx r l once R A C V := by
  intro w t z eq
  obtain ⟨p,u,s,hu,y,g,b,e⟩ := a eq
  exact ⟨p,u,s,hu,y,g,b.trans bound,e⟩

theorem push_room {jobs K : T} (top : h+1≤ H)
    (fit : width K≤ stack W (H-(h+1))) (s : width jobs≤4*continuationWidth W W) :
    width (.pair jobs K)≤ stack W (H-h) := by
  rw [show H-h=H-(h+1)+1 by omega]
  unfold stack at fit ⊢
  rw [Nat.mul_succ,TreeIO.pair_width]
  omega

theorem kids_paid {K : T} {a b c : ℕ}
    (top : h+1≤ H) (fits : output N P H≤ W) (rm : r.params.room≤ W)
    (dw : width (frame ctx r a b c)≤ W)
    (next : ChildLayer D B N W H P h ctx r.params.child U)
    (k : width K≤ stack W (H-(h+1))) :
    ChildrenPaid D B ctx K r a b c (fee D N W H) U W := by
  let req := Trial.request ctx r
  have ks : width K≤ stack W H := k.trans (stack_mono (Nat.sub_le _ _))
  have dw' : width (spec req a b c r.params.room)≤ W := dw
  obtain ⟨wa,wb,wc,wr⟩ := state_width dw'
  have rq : width req≤ W := (width_left (spec req a b c r.params.room)).trans dw'
  intro x y z xa yb zc p qs plan labels
  have key (q : ℕ) (hq : q∈qs) : width (childRequest req.left q (pointSlope q p.point))≤ W :=
    (next q _ (labels q hq).1 (labels q hq).2).1
  apply child_bounds (N:=N) rq ks (lower_num xa wa) (lower_num yb wb) (lower_num zc wc) rm plan
    (fun q h=>(labels q h).2) key
  intro q ps m acc sub mf af v t res consume
  have qmem := sub.sublist.subset List.mem_cons_self
  obtain ⟨qprime,qfit⟩ := labels q qmem
  let jobs := waiting (spec req (x+1) y z r.params.room) p ps m acc
  have jw : width jobs≤4*continuationWidth W W := by
    have d := spec_width rq (lower_num xa wa) (lower_num yb wb) (lower_num zc wc) wr
    have lq := (list_suffix_width ((List.suffix_cons q ps).trans sub)).trans (plan_labels plan)
    have rm' : m.size≤ W := lower_num (show m≤ r.params.room by omega) wr
    have ac := af.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right W (show r.params.room-(m+1)≤ W by omega)) 1)
    exact waiting_bound' d (plan_atom plan) lq rm' ac
  obtain ⟨we,go⟩ := (next q (pointSlope q p.point) qprime qfit).2 consume
  exact ⟨we.trans ((output_mono (by omega : h≤ H)).trans fits), go (.pair jobs K) (push_room top k jw)⟩

def debit (F R A U raw alg cand room : ℕ) :=
  F + QuotaPrice F R A ((room+1)*(U+2*F)) raw alg cand

theorem open_run {K : T} {d : Dispatched N} (b : Boundary D key d W)
    (ks : width K≤ stack W H) (hx : width (dispatchState (dispatchTree d) K) ≤ W+stack W H+12)
    (w : List Bool) :
    Run D B (requestState key K) (dispatchState (dispatchTree d) K) w w (fee D N W H) := by
  have sz := req_width b.1 ks
  exact idle_paid (schedule_enter key K) (commit_enter b.2.2 K)
    (W:=envelope N W (stack W H)) (by unfold envelope;omega) w

theorem layer_frame (top : h+1≤ H) (fits : output N P H≤ W)
    (room : r.params.room≤ N.size+1) (rm : r.params.room≤ W)
    (core : Boundary D key (.frame ctx r i j k) W)
    (law : TrialPaid B ctx r l once R A 0 P)
    (next : ChildLayer D B N W H P h ctx r.params.child U) :
    Layer D B N W H P (h+1) key (BitYSource.Frame.run once i j k)
      (debit (fee D N W H) R A U i j k r.params.room) := by
  obtain ⟨kw,dw,dc⟩ := core
  refine ⟨kw,?_⟩
  intro w t o hit
  have big := output_ge (P:=P) (h:=h+1) (N:=N)
  constructor
  · apply frame_width_result _ (by omega) hit
    intro w t z eq
    obtain ⟨p,u,s,hu,y,g,b,e⟩ := law eq
    exact finished_width room next.out g b y
  intro K kfit
  let req := Trial.request ctx r
  let S := stack W H
  let F := fee D N W H
  have ks : width K≤ S := kfit.trans (stack_mono (Nat.sub_le _ _))
  have dw' : width (spec req i j k r.params.room)≤ W := dw
  obtain ⟨wa,wb,wc,wr⟩ := state_width dw'
  have rq : width req≤ W := (width_left (spec req i j k r.params.room)).trans dw'
  have sw := frame_width dw' ks
  have go : Run D B (requestState key K) (frameState (frame ctx r i j k) K) w w F :=
    open_run (d:=.frame ctx r i j k) ⟨kw,dw,dc⟩ ks (sw.trans (by unfold S;omega)) w
  have laps := lap_bounds (N:=N) (D:=D) (B:=B) rq ks wa wb wc rm
  have more := kids_paid (a:=i) (b:=j) (c:=k) (r:=r) top fits rm dw next kfit
  have valid : TrialPaid B ctx r l once R A 0 W := law.increase (show P≤ W from le_trans (by omega : P≤ output N P (h+1))
    ((output_mono top).trans fits))
  have paid := frame_paid valid laps more le_rfl le_rfl le_rfl hit
  rw [Nat.zero_add] at paid
  exact go.trans paid

end BitTape.Private.Source
#print axioms BitTape.Private.Source.layer_frame
