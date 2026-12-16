module

public import BitTapePrivateSourceWidths
public import BitTapePrivateSourcePath

@[expose] public section

/-! Every trampoline lap has a polynomial deterministic overhead and
adds the suspended trial price unchanged. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open BitYCost (Call)
open BitYFeasible (Small)
open TreeIO (state width)
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000

structure Load where
  x : T
  a : T
  b : T
  y : T
  start : Bool
  stop : Bool
  u : ℕ
  v : ℕ

def Load.size (s : Load) := width s.x+width s.a+width s.b+width s.y+s.u+s.v

theorem small (D : T) : Small Load.size fun s=>Suspend.overhead scheduleCode (commitCode D)
    s.x s.a s.b s.y s.start s.stop s.u s.v+2 := by
  have h := Small.scale (w:=Load.size)
  exact (Suspend.overhead_small scheduleCode (commitCode D)
    (h.mono (by intro s; unfold Load.size; omega))
    (h.mono (by intro s; unfold Load.size; omega))
    (h.mono (by intro s; unfold Load.size; omega))
    (h.mono (by intro s; unfold Load.size; omega))
    (h.mono (by intro s; unfold Load.size; omega))
    (h.mono (by intro s; unfold Load.size; omega))).add (.const 2)

def exponent (D : T) := Classical.choose (small D)
def localFee (D : T) (W : ℕ) := (W+2)^exponent D

def Run (D : T) (B : Draw.Block Pair.Port) (x y : T) (w t : List Bool) (n : ℕ) : Prop :=
  ∃ u, w=u++t ∧ (step D B).Travel .second (state x true) (state y true) u n

variable {D : T} {B : Draw.Block Pair.Port} {x y z a b : T} {u v W n m : ℕ} {w s t : List Bool}

theorem Run.trans (a : Run D B x y w s n) (b : Run D B y z s t m) : Run D B x z w t (n+m) := by
  obtain ⟨u,e,h⟩ := a
  obtain ⟨v,f,k⟩ := b
  exact ⟨u++v,by simp only [e,f,List.append_assoc],h.trans k⟩

theorem Run.mono (p : Run D B x y w t n) (h : n ≤ m) : Run D B x y w t m := by
  obtain ⟨u,eq,run⟩ := p
  exact ⟨u,eq,run.mono h⟩

theorem idle_paid (r : Call scheduleCode x (.pair .nil .nil) u)
    (c : Call (commitCode D) (.pair .nil x) (.pair y (.bit true)) v)
    (fit : width x+2+width y+u+v≤W) (w : List Bool) : Run D B x y w w (localFee D W) := by
  have s : (Load.mk x .nil .nil y false true u v).size≤W := by
    simp only [Load.size,TreeIO.nil_width]
    omega
  have k := (Classical.choose_spec (small D) _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right s 2) _)
  have tr := (Suspend.idle B r c).travel (BitTape.Private.Source.active_ne x)
  exact ⟨[],rfl,tr.mono k⟩

theorem draw_paid (r : Call scheduleCode x (.pair a (.bit true)) u)
    (c : Call (commitCode D) (.pair b x) (.pair y (.bit true)) v)
    (length : width x+width a+width b+width y+u+v≤W)
    {coins : List Bool} (eq : w=coins++t) (cut : B.Exec (state a true) (state b false) coins n) :
    Run D B x y w t (localFee D W+n) := by
  have s : (Load.mk x a b y true true u v).size≤W := length
  have k := (Classical.choose_spec (small D) _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right s 2) _)
  have tr := (Suspend.go r cut c).travel (BitTape.Private.Source.active_ne x)
  refine ⟨coins,eq,tr.mono ?_⟩
  change Suspend.overhead scheduleCode (commitCode D) x a b y true true u v+2≤localFee D W at k
  unfold Suspend.overhead at k
  unfold Suspend.roundFee
  omega

def FramePrice (D : T) (W R A C U raw alg cand room : ℕ) :=
  (raw+1)*localFee D W + raw*R + alg*A + cand*(C+(room+1)*(U+2*localFee D W))

end BitTape.Private.Source

/-! Charge each frame against its three stopped quotas. The local
receipt bounds are independent of the child traversal cost. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open FifthRecursiveSourceTransaction (Result)
open FifthSourceIncidence (pointSlope)
open BitYSource.Rank (Request)
open BitYSource.Kids (Branch walk read)
open BitPrivateFrameInput (charge)
open SmallFactorStreamedTrials (Input)
open TreeIO (state width)
set_option maxRecDepth 27000
set_option maxHeartbeats 4200000

variable {N : ℕ} {D : T} {B : Draw.Block Pair.Port}

/-- Local workspace budget for a single frame. `C` prices only calls
made while this frame is active. Child calls use their own budget. -/
structure LapBounds (D : T) (B : Draw.Block Pair.Port) (req K : T)
    (a b c r F W : ℕ) where
  end_run : ∀ x y z, x≤a → y≤b → z≤c → (x=0 ∨ y=0 ∨ z=0) → ∀ w,
    Run D B (frameState (spec req x y z r) K) (returnState failed K) w w F
  step_run : ∀ x y z, x+1≤a → y+1≤b → z+1≤c → ∀ p : Trial.Plan, width (Trial.tree p)≤W →
    ∀ {w s u : List Bool} {n : ℕ}, w=u++s →
      B.Exec (state req true) (state (Trial.tree p) false) u n →
      Run D B (frameState (spec req (x+1) (y+1) (z+1) r) K)
        (match p with
         | .early v => frameState (spec req x (y+1-(CommonField.flag v)) (z+1) r) K
         | .run a qs => childrenState (waiting (spec req (x+1) (y+1) (z+1) r) a qs r []) K)
        w s (F+n)

/-- A child's full traversal starts after entry and ends before parent
restoration. Restoring the parent is charged to the enclosing frame. -/
structure ChildBounds (D : T) (B : Draw.Block Pair.Port) (req K : T)
    (a : Atom) (qs : List ℕ) (raw alg cand room F U : ℕ) (f : Branch N) (W : ℕ) where
  leaf : ∀ m acc w, m≤room → width (Log.wordTree acc)≤(room-m)*W+1 →
    Run D B (childrenState (waiting (spec req (raw+1) alg cand room) a [] m acc) K)
      (resumed (.row (a::acc) : Outcome N Word) req K raw alg cand room) w w F
  exhausted : ∀ q ps acc w, (q::ps)<:+qs → width (Log.wordTree acc)≤room*W+1 →
    Run D B (childrenState (waiting (spec req (raw+1) alg cand room) a (q::ps) 0 acc) K)
      (resumed (.failed : Outcome N Word) req K raw alg cand room) w w F
  enter : ∀ q ps m acc w, (q::ps)<:+qs → m+1≤room → width (Log.wordTree acc)≤(room-(m+1))*W+1 → q.Prime →
    Run D B (childrenState (waiting (spec req (raw+1) alg cand room) a (q::ps) (m+1) acc) K)
      (requestState (childRequest req.left q (pointSlope q a.point))
        (.pair (waiting (spec req (raw+1) alg cand room) a ps m acc) K)) w w F
  call : ∀ q ps m acc, (q::ps)<:+qs → m+1≤room → width (Log.wordTree acc)≤(room-(m+1))*W+1 →
    ∀ w t o, read f a.point q w=some (o,t) → width (outTree o)≤W ∧
      Run D B (requestState (childRequest req.left q (pointSlope q a.point))
        (.pair (waiting (spec req (raw+1) alg cand room) a ps m acc) K))
        (returnState (outTree o) (.pair (waiting (spec req (raw+1) alg cand room) a ps m acc) K)) w t U
  back_row : ∀ ps m acc head w, ps<:+qs → m+1≤room →
    width (Log.wordTree acc)≤(room-(m+1))*W+1 → width (outTree (.row head : Outcome N Word))≤W →
    Run D B (returnState (outTree (.row head : Outcome N Word))
        (.pair (waiting (spec req (raw+1) alg cand room) a ps m acc) K))
      (childrenState (waiting (spec req (raw+1) alg cand room) a ps m (acc++head)) K) w w F
  back_bad : ∀ ps m acc (o : Outcome N Word) w, ps<:+qs → m+1≤room →
    width (Log.wordTree acc)≤(room-(m+1))*W+1 → width (outTree o)≤W → (∀ v, o≠.row v) →
    Run D B (returnState (outTree o) (.pair (waiting (spec req (raw+1) alg cand room) a ps m acc) K))
      (resumed o req K raw alg cand room) w w F

theorem child_paid {req K : T} {a : Atom} {qs : List ℕ} {raw alg cand room F U W : ℕ} {f : Branch N}
    (L : ChildBounds D B req K a qs raw alg cand room F U f W)
    (prime : ∀ q∈qs,q.Prime) (ps : List ℕ) (qfit : ps<:+qs) (m : ℕ) (mfit : m≤room)
    (acc : Word) (fit : width (Log.wordTree acc)≤(room-m)*W+1)
    {w t : List Bool} {o : Outcome N Word} (hit : walk f a.point m ps w=some (o,t)) :
    Run D B (childrenState (waiting (spec req (raw+1) alg cand room) a ps m acc) K)
      (resumed (prefixed (a::acc) o) req K raw alg cand room) w t (m*(U+2*F)+F) := by
  induction ps generalizing m acc w t o with
  | nil =>
    have eq : walk f a.point m [] w=some (.row [],w) := by cases m <;> rfl
    rw [eq] at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    simpa only [prefixed,List.append_nil] using
      (L.leaf m acc w mfit fit).mono (Nat.le_add_left F (m*(U+2*F)))
  | cons q ps ih =>
    cases m with
    | zero =>
      change some (.failed,w)=some (o,t) at hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      simpa only [prefixed,Nat.zero_mul,Nat.zero_add] using L.exhausted q ps acc w qfit (by simpa only [Nat.sub_zero] using fit)
    | succ m =>
      rw [BitYSource.Kids.cons] at hit
      have p := prime q (qfit.sublist.subset List.mem_cons_self)
      have h : ps<:+qs := (List.suffix_cons q ps).trans qfit
      have go := L.enter q ps m acc w qfit mfit fit p
      cases seen : read f a.point q w with
      | none => rw [seen] at hit; contradiction
      | some ans =>
        obtain ⟨child,s⟩ := ans
        obtain ⟨cw,call⟩ := L.call q ps m acc qfit mfit fit w s child seen
        have ran := go.trans call
        rw [seen] at hit
        cases child with
        | failed =>
          change some (.failed,s)=some (o,t) at hit
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          exact (ran.trans (L.back_bad ps m acc .failed s h mfit fit cw (by nofun))).mono (by rw [Nat.succ_mul]; omega)
        | factor d safe =>
          change some (.factor d safe,s)=some (o,t) at hit
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          exact (ran.trans (L.back_bad ps m acc (.factor d safe) s h mfit fit cw (by nofun))).mono (by rw [Nat.succ_mul]; omega)
        | row head =>
          change BitYPublic.mapReply (head++·) (walk f a.point m ps s)=some (o,t) at hit
          rcases next : walk f a.point m ps s with _|⟨child',s'⟩
          · rw [next] at hit
            contradiction
          have moved := L.back_row ps m acc head s h mfit fit cw
          have headWidth : width (Log.wordTree head)≤W := (width_right _).trans cw
          have f' : width (Log.wordTree (acc++head))≤(room-m)*W+1 := by
            have sum := word_append acc head
            rw [show room-m=(room-(m+1))+1 by omega, Nat.succ_mul]
            omega
          have tail := ih h m (by omega) (acc++head) f' next
          cases child' <;> rw [next] at hit
          all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          all_goals
            refine (by simpa only [BitYPublic.mapRow,prefixed,List.cons_append,List.append_assoc] using ran.trans (moved.trans tail) :
              Run D B _ _ w _ _).mono ?_
            rw [Nat.succ_mul m]
            omega

end BitTape.Private.Source

/-! Private and public drives use the same frame ledger. A run plan
spends the candidate charge before opening the child traversal. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open BitYSource.Rank (Request)
open BitPrivateFrameInput (charge)
open SmallFactorStreamedTrials (Input)
open TreeIO (state width)
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000

variable {N : ℕ} {D : T} {B : Draw.Block Pair.Port}

def TrialPaid (B : Draw.Block Pair.Port) (ctx : T) (r : Request N) (l : Bool)
    (once : Input (Result N Unit)) (R A C W : ℕ) : Prop :=
  ∀ {w t : List Bool} {z : Result N Unit}, once w=some (z,t) →
    ∃ (p : Trial.Plan) (u s : List Bool), w=u++s ∧ Trial.finish l r p s=some (z,t) ∧
      (∀ q∈Trial.labels p,q.Prime ∧ q.size≤3*N.size+1) ∧ width (Trial.tree p)≤W ∧
      B.Exec (state (Trial.request ctx r) true) (state (Trial.tree p) false) u
        (R+BitYSource.Frame.expense A C (some (z,t)))

def ChildrenPaid (D : T) (B : Draw.Block Pair.Port) (ctx K : T) (r : Request N)
    (a b c F U W : ℕ) :=
  ∀ x y z, x+1≤a → y≤b → z≤c → ∀ (p : MainInternalRequestLoop.Atom) (qs : List ℕ),
     width (Trial.tree (.run p qs))≤W → (∀ q∈qs,q.Prime ∧ q.size≤3*N.size+1) →
     ChildBounds D B (Trial.request ctx r) K p qs x y z r.params.room F U r.params.child W

theorem trial_paid {ctx K : T} {r : Request N} {l : Bool} {once : Input (Result N Unit)}
    {a b c F U W R A C : ℕ} (law : TrialPaid B ctx r l once R A C W)
    (laps : LapBounds D B (Trial.request ctx r) K a b c r.params.room F W)
    (children : ChildrenPaid D B ctx K r a b c F U W)
    {raw alg cand : ℕ} (ra : raw+1≤a) (aa : alg+1≤b) (ca : cand+1≤c)
    {w t : List Bool} {ev : Result N Unit} (hit : once w=some (ev,t)) :
    let req := Trial.request ctx r
    let m := r.params.room
    Run D B (frameState (spec req (raw+1) (alg+1) (cand+1) m) K)
      (after req K raw (alg+1) (cand+1) m ev) w t
      (F+R+BitYSource.Frame.expense A (C+(m+1)*(U+2*F)) (some (ev,t))) := by
  let req := Trial.request ctx r
  let room := r.params.room
  obtain ⟨p,u,s,eq,reply,labels,wp,run⟩ := law hit
  have go := laps.step_run raw alg cand ra aa ca p wp eq run
  cases p with
  | early v =>
    change BitYSource.Point.declined N v s=some (ev,t) at reply
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj reply)
    have fee (g : ℕ) : BitYSource.Frame.expense A g (BitYSource.Point.declined N v s)=v.toNat*A := by
      cases v <;> simp [BitYSource.Frame.expense,BitYSource.Point.declined,charge,
        BitPrivateFrameInput.properMark,CommonField.flag]
    change Run D B _ _ w s (F+(R+BitYSource.Frame.expense A C (BitYSource.Point.declined N v s))) at go
    change Run D B _ _ w s (F+R+BitYSource.Frame.expense A (C+(room+1)*(U+2*F))
      (BitYSource.Point.declined N v s))
    rw [fee] at go
    rw [fee]
    cases v <;> exact go.mono (by omega)
  | run p qs =>
    have source := reply
    change (BitYPublic.mapReply (fun ws=>p::ws) (BitYSource.Kids.walk r.params.child p.point room qs s)).map
      (fun z=>(BitYSource.Point.won l z.1,z.2))=some (ev,t) at source
    rcases ht : BitYSource.Kids.walk r.params.child p.point room qs s with _|⟨o,t'⟩
    · rw [ht] at source
      contradiction
    have e : some (BitYSource.Point.won l (prefixed [p] o),t')=some (ev,t) := by
      rw [ht] at source
      cases o <;> exact source
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    let pay := children raw (alg+1) (cand+1) ra aa ca p qs wp labels
    have suffix : qs<:+qs := ⟨[],rfl⟩
    have sub := child_paid pay (fun q h=>(labels q h).1) qs suffix room le_rfl []
      (by simp [Log.wordTree,BitYPrivate.listTree,TreeIO.nil_width]) ht
    have bound : F+(R+BitYSource.Frame.expense A C (some (BitYSource.Point.won l (prefixed [p] o),t')))+
          (room*(U+2*F)+F) ≤
        F+R+BitYSource.Frame.expense A (C+(room+1)*(U+2*F)) (some (BitYSource.Point.won l (prefixed [p] o),t')) := by
      change F+(R+(1*A+1*C))+(room*(U+2*F)+F)≤F+R+(1*A+1*(C+(room+1)*(U+2*F)))
      simp only [Nat.succ_mul]
      omega
    cases o <;> exact (go.trans sub).mono bound


def QuotaPrice (F R A C raw alg cand : ℕ) := (raw+1)*F+raw*R+alg*A+cand*C

theorem quota_step {F R A C raw alg cand : ℕ} (ev : Result N Unit) (t : List Bool) :
    F+R+BitYSource.Frame.expense A C (some (ev,t))+
      QuotaPrice F R A C raw (alg+1-(charge ev).algebraic) (cand+1-(charge ev).candidates) ≤
      QuotaPrice F R A C (raw+1) (alg+1) (cand+1) := by
  obtain ⟨a,c⟩ := BitYSource.Frame.cost_le ev
  have merge (b n m : ℕ) (bfit : b≤1) : b*m+(n+1-b)*m=(n+1)*m := by
    rw [←Nat.add_mul,Nat.add_comm b,Nat.sub_add_cancel (by omega)]
  have p := merge (charge ev).algebraic alg A a
  have q := merge (charge ev).candidates cand C c
  simp only [QuotaPrice,BitYSource.Frame.expense]
  rw [Nat.succ_mul (raw+1),Nat.succ_mul raw R]
  omega

theorem frame_paid {ctx K : T} {r : Request N} {l : Bool} {once : Input (Result N Unit)}
    {a b c F U W R A C : ℕ} (law : TrialPaid B ctx r l once R A C W)
    (laps : LapBounds D B (Trial.request ctx r) K a b c r.params.room F W)
    (children : ChildrenPaid D B ctx K r a b c F U W)
    {raw alg cand : ℕ} (ra : raw≤a) (aa : alg≤b) (ca : cand≤c)
    {w t : List Bool} {o : Outcome N Word} (hit : BitYSource.Frame.run once raw alg cand w=some (o,t)) :
    Run D B (frameState (frame ctx r raw alg cand) K) (returnState (outTree o) K) w t
      (QuotaPrice F R A (C+(r.params.room+1)*(U+2*F)) raw alg cand) := by
  let req := Trial.request ctx r
  let room := r.params.room
  induction raw generalizing alg cand w with
  | zero =>
    change some (.failed,w)=some (o,t) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact (laps.end_run 0 alg cand ra aa ca (.inl rfl) w).mono (by unfold QuotaPrice; simp; omega)
  | succ raw ih =>
    cases alg with
    | zero =>
      change some (.failed,w)=some (o,t) at hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact (laps.end_run (raw+1) 0 cand ra aa ca (.inr (.inl rfl)) w).mono (by unfold QuotaPrice; rw [Nat.succ_mul]; omega)
    | succ alg =>
      cases cand with
      | zero =>
        change some (.failed,w)=some (o,t) at hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact (laps.end_run (raw+1) (alg+1) 0 ra aa ca (.inr (.inr rfl)) w).mono
          (by unfold QuotaPrice; rw [Nat.succ_mul]; omega)
      | succ cand =>
        rw [BitYSource.Frame.again] at hit
        rcases e : once w with _|⟨ev,s⟩
        · simp only [e,BitYSource.Frame.next] at hit
          contradiction
        have pay := trial_paid law laps children ra aa ca e
        dsimp only at pay
        let Z := C+(room+1)*(U+2*F)
        have debt := quota_step (F:=F) (R:=R) (A:=A) (C:=Z) (raw:=raw) (alg:=alg) (cand:=cand) ev s
        by_cases bad : ev.outcome.failedFlag=true
        · simp only [e,BitYSource.Frame.next,ite_eq_left bad] at hit
          have tail := ih (by omega) ((Nat.sub_le _ _).trans aa) ((Nat.sub_le _ _).trans ca) hit
          rw [show after req K raw (alg+1) (cand+1) room ev =
            frameState (spec req raw (alg+1-(charge ev).algebraic) (cand+1-(charge ev).candidates) room) K by
              simp only [after,ite_eq_left bad]] at pay
          exact (pay.trans tail).mono debt
        · simp only [e,BitYSource.Frame.next,ite_eq_right bad] at hit
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          refine (by simpa only [frame,after,ite_eq_right bad] using pay : Run D B _ _ w s _).mono ?_
          exact (Nat.le_add_right _ _).trans debt

end BitTape.Private.Source
#print axioms BitTape.Private.Source.frame_paid

/-! The local width bound separates the request and event from the
saved parent words. All arithmetic in a local lap has binary operands. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open BitYCost (Call)
open TreeIO (width)
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

def envelope (N W S : ℕ) :=
  1000*(continuationWidth W W+S+W+2)+BitYFlagGates.slopeCost N W

theorem spec_width {req : T} {a b c r W : ℕ}
    (q : width req≤W) (ha : a.size≤W) (hb : b.size≤W) (hc : c.size≤W) (hr : r.size≤W) :
    width (spec req a b c r)≤17*W+8 := by
  have h₁ := BitTape.Genus.width_num a
  have h₂ := BitTape.Genus.width_num b
  have h₃ := BitTape.Genus.width_num c
  have h₄ := BitTape.Genus.width_num r
  simp only [spec,TreeIO.pair_width]
  omega

theorem waiting_bound {req : T} {a b c r W F : ℕ} {p : Atom} {qs : List ℕ} {acc : Word}
    (d : width (spec req a b c r)≤17*W+8) (hp : width (Log.atomTree p)≤W)
    (hq : width (labelList qs)≤W) (hr : F.size≤W)
    (hw : width (Log.wordTree acc)≤W*W+1) :
    width (waiting (spec req a b c r) p qs F acc)≤continuationWidth (4*W+5) W := by
  have hf := BitTape.Genus.width_num F
  have m := Nat.mul_le_mul_left W (show W≤4*W+5+1 by omega)
  simp only [waiting,continuationWidth,TreeIO.pair_width]
  omega

theorem tag_bounds (i : ℕ) (hi : i≤3) : width (T.tag i)≤7 := by
  interval_cases i <;> decide

theorem req_width {x K : T} {W S : ℕ} (h : width x≤W) (s : width K≤S) :
    width (requestState x K)≤W+S+9 := by
  have t := tag_bounds 0 (by decide)
  simp only [requestState,TreeIO.pair_width]
  omega

theorem frame_width {x K : T} {W S : ℕ} (h : width x≤W) (s : width K≤S) :
    width (frameState x K)≤W+S+9 := by
  have t := tag_bounds 1 (by decide)
  simp only [frameState,TreeIO.pair_width]
  omega

theorem children_width {x K : T} {W S : ℕ} (h : width x≤W) (s : width K≤S) :
    width (childrenState x K)≤W+S+9 := by
  have t := tag_bounds 2 (by decide)
  simp only [childrenState,TreeIO.pair_width]
  omega

theorem return_width {x K : T} {W S : ℕ} (h : width x≤W) (s : width K≤S) :
    width (returnState x K)≤W+S+9 := by
  have t := tag_bounds 3 (by decide)
  simp only [returnState,TreeIO.pair_width]
  omega

theorem failed_width : width failed≤5 := by decide

theorem lower_num {i a W : ℕ} (h : i≤a) (s : a.size≤W) : i.size≤W :=
  (Nat.size_le_size h).trans s

theorem waiting_bound' {req : T} {a b c r W F : ℕ} {p : Atom} {qs : List ℕ} {acc : Word}
    (d : width (spec req a b c r)≤17*W+8) (hp : width (Log.atomTree p)≤W)
    (hq : width (labelList qs)≤W) (hr : F.size≤W)
    (hw : width (Log.wordTree acc)≤W*W+1) :
    width (waiting (spec req a b c r) p qs F acc)≤4*continuationWidth W W := by
  have hf := BitTape.Genus.width_num F
  have hmul := Nat.mul_le_mul_left W (show W≤W+1 by omega)
  simp only [waiting,continuationWidth,TreeIO.pair_width]
  omega

theorem failed_state_width {req K : T} {x y z r W S : ℕ}
    (rq : width req≤W) (xs : x.size≤W) (ys : y.size≤W) (zs : z.size≤W)
    (rs : r.size≤W) (ks : width K≤S) :
    width (frameState (spec req x y z r) K)≤17*W+S+17 :=
  (frame_width (spec_width rq xs ys zs rs) ks).trans_eq (by omega)

end BitTape.Private.Source

/-! Depletion tests and completed trial plans use the common local
polynomial. The latter add exactly one receipt for the trial block. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open TreeIO (width)
variable {N W S a b c r : ℕ} {D req K : T} {B : Draw.Block Pair.Port}
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000

theorem lap_bounds (rq : width req≤W) (ks : width K≤S) (wa : a.size≤W)
    (wb : b.size≤W) (wc : c.size≤W) (wr : r≤W) :
    LapBounds D B req K a b c r (localFee D (envelope N W S)) W := by
  have rs : r.size≤W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans wr
  constructor
  · intro x y z xa yb zc zero w
    have xw := lower_num xa wa
    have yw := lower_num yb wb
    have zw := lower_num zc wc
    have s := failed_state_width rq xw yw zw rs ks
    have o := return_width failed_width ks
    exact idle_paid (schedule_end req K zero) (commit_empty D _ K) (by unfold envelope; omega) w
  · intro x y z xa yb zc p wp w s u n eq run
    have xw := lower_num xa wa
    have yw := lower_num yb wb
    have zw := lower_num zc wc
    have src := failed_state_width rq xw yw zw rs ks
    have ck := schedule_trial (raw:=x+1) (alg:=y+1) (cand:=z+1) (room:=r) req K
      (Nat.succ_pos x) (Nat.succ_pos y) (Nat.succ_pos z)
    cases p with
    | early v =>
      have got := plan_early N K req x (y+1) (z+1) r v
      have xw' := lower_num (Nat.le_succ x) xw
      have yw' := lower_num (Nat.sub_le (y+1) v.toNat) yw
      have dest := failed_state_width rq xw' yw' zw rs ks
      have call := commit_trial D (by nofun : Trial.tree (.early v)≠.nil) got
      have physical := draw_paid ck call (W:=envelope N W S) (by unfold envelope;omega) eq run
      cases v <;> exact physical
    | run p qs =>
      have ap := plan_atom wp
      have lq := plan_labels wp
      have d := spec_width rq xw yw zw rs
      have v := waiting_bound' d ap lq rs (acc:=[]) (by simp [Log.wordTree,BitYPrivate.listTree])
      have dest := children_width v ks
      have c := commit_trial D (by nofun : Trial.tree (.run p qs)≠.nil) (plan_run K p qs req (x+1) (y+1) (z+1) r)
      have run' := draw_paid ck c (W:=envelope N W S) (by unfold envelope;omega) eq run
      exact run'

end BitTape.Private.Source

/-! Local child dispatch and restoration costs. Each completed child
is appended exactly once to the saved parent word. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open FifthSourceIncidence (pointSlope)
open BitYSource.Kids (Branch read)
open TreeIO (width)
set_option maxHeartbeats 4250000
set_option maxRecDepth 25000

theorem list_suffix_width {qs ps : List ℕ} (h : ps<:+qs) : width (labelList ps)≤width (labelList qs) := by
  obtain ⟨xs,rfl⟩ := h
  induction xs with
  | nil => exact le_rfl
  | cons p xs ih =>
    exact ih.trans (width_right (labelList (p::(xs++ps))))

def ChildCalls (D : T) (B : Draw.Block Pair.Port) (req K : T)
    {N : ℕ} (a : Atom) (qs : List ℕ) (raw alg cand room U : ℕ) (f : Branch N) (W : ℕ) : Prop :=
  ∀ q ps m acc, (q::ps)<:+qs → m+1≤room → width (Log.wordTree acc)≤(room-(m+1))*W+1 →
    ∀ w t o, read f a.point q w=some (o,t) → width (outTree o)≤W ∧
      Run D B (requestState (childRequest req.left q (pointSlope q a.point))
        (.pair (waiting (spec req (raw+1) alg cand room) a ps m acc) K))
        (returnState (outTree o) (.pair (waiting (spec req (raw+1) alg cand room) a ps m acc) K)) w t U

theorem child_bounds {D : T} {B : Draw.Block Pair.Port} {N W S U raw alg cand room : ℕ}
    {req K : T} {f : Branch N} {a : Atom} {qs : List ℕ} (rq : width req≤W) (ks : width K≤S)
    (wr : (raw+1).size≤W) (wa : alg.size≤W) (wc : cand.size≤W) (rm : room≤W)
    (plan : width (Trial.tree (.run a qs))≤W)
    (qsize : ∀ q∈qs,q.size≤3*N.size+1)
    (key : ∀ q∈qs,width (childRequest req.left q (pointSlope q a.point))≤W)
    (calls : ChildCalls D B req K a qs raw alg cand room U f W) :
    ChildBounds D B req K a qs raw alg cand room (localFee D (envelope N W S)) U f W := by
  let d := spec req (raw+1) alg cand room
  let F := 4*continuationWidth W W
  have rsz : room.size≤W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans rm
  have ds : width d≤17*W+8 := spec_width rq wr wa wc rsz
  have atom := plan_atom plan
  have labels := plan_labels plan
  have wide {ps : List ℕ} {acc : Word} {m : ℕ} (sub : ps<:+qs) (mf : m≤room)
      (ac : width (Log.wordTree acc)≤room*W+1) : width (waiting d a ps m acc)≤F := by
    have v := (list_suffix_width sub).trans labels
    have fr := lower_num mf rsz
    exact waiting_bound' ds atom v fr (ac.trans (by have := Nat.mul_le_mul_right W rm; omega))
  have app {acc : Word} {m : ℕ} (h : width (Log.wordTree acc)≤(room-m)*W+1) :
      width (Log.wordTree acc)≤room*W+1 :=
    h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right W (Nat.sub_le _ _)) _)
  have frame_end : width (frameState (spec req raw (alg-1) (cand-1) room) K)≤17*W+S+17 :=
    failed_state_width rq (lower_num (Nat.le_succ _) wr) (lower_num (Nat.sub_le _ _) wa)
      (lower_num (Nat.sub_le _ _) wc) rsz ks
  have resume : resumeFee raw alg cand≤45*W+170 := by unfold resumeFee; omega
  have pending {ps : List ℕ} {m : ℕ} {acc : Word} (s : width (waiting d a ps m acc)≤F) :
      width (.pair (waiting d a ps m acc) K)≤F+S+1 := by simp only [TreeIO.pair_width]; omega
  constructor
  · intro m acc w mfit fit
    have sz := lower_num mfit rsz
    have nil : ([] : List ℕ)<:+qs := List.nil_suffix
    have hw := waiting_bound' ds atom ((list_suffix_width nil).trans labels) sz
      ((app fit).trans (by have := Nat.mul_le_mul_right W rm; omega))
    have src := children_width hw ks
    have go := kids_empty N req K a acc raw alg cand room m
    have o : width (outTree (.row (a::acc) : Outcome N Word))≤F := by
      have ac := app fit
      have tag := tag_bounds 1 (by decide)
      have prod := Nat.mul_le_mul_right W rm
      have v : width (Log.wordTree (a::acc))=width (Log.atomTree a)+width (Log.wordTree acc)+1 := TreeIO.pair_width _ _
      simp only [outTree,TreeIO.pair_width,v,F,continuationWidth]
      have h := Nat.mul_le_mul_left W (show W≤W+1 by omega)
      omega
    have dest := return_width o ks
    refine idle_paid (schedule_kids _ K) (commit_kids D go) ?_ w
    simp only [resumed,Outcome.failedFlag,Bool.false_eq_true,ite_false]
    unfold envelope F at *
    omega
  · intro q ps acc w sub fit
    have src := children_width (wide (m:=0) sub (Nat.zero_le _) fit) ks
    have h := kids_empty_room N req K a acc raw alg cand room q ps
    refine idle_paid (schedule_kids _ K) (commit_kids D h) ?_ w
    simp only [resumed,Outcome.failedFlag,ite_true]
    dsimp only [d] at src
    unfold envelope F at *
    omega
  · intro q ps m acc w sub mfit fit prime
    have hr := lower_num mfit rsz
    have qmem := sub.sublist.subset List.mem_cons_self
    have slope := BitYFlagGates.slope_bound (N:=N) (point_width atom) (qsize q qmem)
    have src := children_width (wide (m:=m+1) sub mfit (app fit)) ks
    have pend := pending (wide ((List.suffix_cons q ps).trans sub) (by omega) (app fit) (m:=m))
    have dst := req_width (key q qmem) pend
    change width (requestState (childRequest d.left.left q (pointSlope q a.point))
      (.pair (waiting d a ps m acc) K))≤W+(F+S+1)+9 at dst
    have call := kids_enter d K a q m ps acc prime.pos
    exact idle_paid (schedule_kids _ K) (commit_kids D call) (by unfold envelope F at *; omega) w
  · exact calls
  · intro ps m acc head w sub mfit fit ow
    have hw : width (Log.wordTree head)≤W := (width_right _).trans ow
    have ht : width (Log.wordTree (acc++head))≤(room-m)*W+1 := by
      have h := word_append acc head
      rw [show room-m=room-(m+1)+1 by omega,Nat.succ_mul]
      omega
    have q := wide sub (by omega) (app fit) (m:=m)
    have src := return_width ow (pending q)
    have dst := children_width (wide (m:=m) sub (by omega) (app ht)) ks
    have al := word_lower acc
    have ac := app fit
    have roomSize := Nat.mul_le_mul_right W rm
    have lift := Nat.mul_le_mul_left W (show W≤W+1 by omega)
    have t := back_row N d K a acc head m ps
    exact idle_paid (schedule_back _ _) (commit_back D t) (by unfold envelope F continuationWidth at *; omega) w
  · intro ps m acc o w sub mfit fit ow notRow
    have src := return_width ow (pending (wide sub (by omega) (app fit) (m:=m)))
    have take := back_bad o notRow req K a acc raw alg cand room m ps
    cases o with
    | failed =>
      refine idle_paid (schedule_back _ _) (commit_back D take) ?_ w
      simp only [resumed,Outcome.failedFlag,ite_true]
      dsimp only [d] at src
      unfold envelope F at *
      omega
    | row z => exact (notRow z rfl).elim
    | factor n h =>
      have dst := return_width ow ks
      refine idle_paid (schedule_back _ _) (commit_back D take) ?_ w
      simp only [resumed,Outcome.failedFlag,Bool.false_eq_true,ite_false]
      dsimp only [d] at src
      unfold envelope F at *
      omega

end BitTape.Private.Source
