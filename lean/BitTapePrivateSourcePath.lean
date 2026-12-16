module

public import BitTapePrivateSourceLaps

@[expose] public section

/-! Exact exits and continuations of the ordered child list. Its saved
prefix is linked only after the newly returned child succeeds. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open BitYCost (Within Call)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open FifthSourceIncidence (pointSlope)
open BitYPublic.Children (slopeFee)
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000
variable {N : ℕ}

def resumed {N : ℕ} (z : Outcome N Word) (req K : T) (raw alg cand room : ℕ) :=
  if z.failedFlag then frameState (spec req raw (alg-1) (cand-1) room) K
  else returnState (outTree z) K

def resumeFee (raw alg cand : ℕ) := 15*((raw+1).size+alg.size+cand.size)+170

theorem resume_won (z : Outcome N Word) (req K : T) (raw alg cand room : ℕ) :
    Call frameResumeCode (eventState (paidEvent 1 1 (outTree z)) (spec req (raw+1) alg cand room) K)
      (resumed z req K raw alg cand room) (resumeFee raw alg cand) := by
  cases z with
  | failed =>
    exact resume_failed req K raw alg cand room (BitYSource.Point.won false (.failed : Outcome N Word)) rfl
  | row w =>
    exact (resume_return req K (raw+1) alg cand room (BitYSource.Point.won false (.row w : Outcome N Word)) rfl).mono
      (by unfold resumeFee;omega)
  | factor d h =>
    exact (resume_return req K (raw+1) alg cand room (BitYSource.Point.won false (.factor d h : Outcome N Word)) rfl).mono
      (by unfold resumeFee;omega)

theorem kids_empty (N : ℕ) (req K : T) (a : Atom) (acc : Word) (raw alg cand room m : ℕ) :
    let data := spec req (raw+1) alg cand room
    Call kidsCode (.pair (waiting data a [] m acc) K)
      (resumed (.row (a::acc) : Outcome N Word) req K raw alg cand room) (resumeFee raw alg cand+55) := by
  dsimp only
  apply Call.body
  let d := spec req (raw+1) alg cand room
  have u : Within .arg (TreeIO.frame kidsBody (.pair (waiting d a [] m acc) K) .nil) _ 2 := Within.arg
  have w := u.left
  have o := Within.mk (Within.literal (y:=T.tag 1)) (Within.mk w.right.left w.right.right.right.right)
  have q := Within.mk (Within.literal (y:=num 1)) (Within.mk (Within.literal (y:=num 1)) o)
  have e := q.mk (w.left.mk u.right)
  have got := (resume_won (.row (a::acc) : Outcome N Word) req K raw alg cand room).run Within.literal e
  exact (w.right.right.left.no got).mono (by omega)

theorem kids_empty_room (N : ℕ) (req K : T) (a : Atom) (acc : Word) (raw alg cand room q : ℕ) (qs : List ℕ) :
    let data := spec req (raw+1) alg cand room
    Call kidsCode (.pair (waiting data a (q::qs) 0 acc) K)
      (resumed (.failed : Outcome N Word) req K raw alg cand room) (resumeFee raw alg cand+55) := by
  dsimp only
  apply Call.body
  let d := spec req (raw+1) alg cand room
  have u : Within .arg (TreeIO.frame kidsBody (.pair (waiting d a (q::qs) 0 acc) K) .nil) _ 2 := Within.arg
  have w := u.left
  have o := Within.literal (y:=failed) (ρ:=TreeIO.frame kidsBody (.pair (waiting d a (q::qs) 0 acc) K) .nil)
  have q := Within.mk (Within.literal (y:=num 1)) (Within.mk (Within.literal (y:=num 1)) o)
  have e := q.mk (w.left.mk u.right)
  have got := (resume_won (.failed : Outcome N Word) req K raw alg cand room).run Within.literal e
  have fuel := w.right.right.right.left
  rw [BitXCode.num_zero] at fuel
  exact (w.right.right.left.yes (fuel.no got)).mono (by omega)

theorem kids_enter (data K : T) (a : Atom) (q m : ℕ) (qs : List ℕ) (acc : Word) (hq : 0<q) :
    Call kidsCode (.pair (waiting data a (q::qs) (m+1) acc) K)
      (requestState (childRequest data.left.left q (pointSlope q a.point))
        (.pair (waiting data a qs m acc) K)) (slopeFee a.point q+15*(m+1).size+125) := by
  apply Call.body
  have u : Within .arg (TreeIO.frame kidsBody (.pair (waiting data a (q::qs) (m+1) acc) K) .nil) _ 2 := Within.arg
  have turn := (child_call data K a q m qs acc hq).run Within.literal u
  exact (u.left.right.right.left.yes (u.left.right.right.right.left.positive (Nat.succ_pos _) turn)).mono (by omega)

theorem back_done (o : T) : Call backCode (.pair o .nil) (.pair o (.bit false)) 15 := by
  apply Call.body
  exact (Within.arg.right.no (Within.arg.left.mk Within.literal)).mono (by decide)

theorem back_row (N : ℕ) (data K : T) (a : Atom) (acc w : Word) (m : ℕ) (qs : List ℕ) :
    Call backCode (.pair (outTree (.row w : Outcome N Word)) (.pair (waiting data a qs m acc) K))
      (.pair (childrenState (waiting data a qs m (acc++w)) K) (.bit true)) (20*acc.length+165) := by
  apply Call.body
  have u : Within .arg (TreeIO.frame backBody
      (.pair (outTree (.row w : Outcome N Word)) (.pair (waiting data a qs m acc) K)) .nil) _ 2 := Within.arg
  have h := (child_ok (N:=N) data K a m qs acc w).run Within.literal (u.left.mk u.right)
  exact (u.right.yes ((u.left.left.yes (u.left.left.right.no h)).mk Within.literal)).mono (by omega)

theorem back_bad (z : Outcome N Word) (h : ∀ w, z≠.row w) (req K : T) (a : Atom) (acc : Word)
    (raw alg cand room m : ℕ) (qs : List ℕ) :
    let d := spec req (raw+1) alg cand room
    Call backCode (.pair (outTree z) (.pair (waiting d a qs m acc) K))
      (.pair (resumed z req K raw alg cand room) (.bit true)) (resumeFee raw alg cand+45) := by
  dsimp only
  apply Call.body
  let d := spec req (raw+1) alg cand room
  have u : Within .arg (TreeIO.frame backBody (.pair (outTree z) (.pair (waiting d a qs m acc) K)) .nil) _ 2 := Within.arg
  have p := Within.mk (Within.literal (y:=num 1)) (Within.mk (Within.literal (y:=num 1)) u.left)
  have paid := (resume_won z req K raw alg cand room).run Within.literal (p.mk (u.right.left.left.mk u.right.right))
  cases z with
  | row w => exact (h w rfl).elim
  | failed => exact (u.right.yes ((u.left.left.no paid).mk Within.literal)).mono (by omega)
  | factor n safe => exact (u.right.yes ((u.left.left.yes (u.left.left.right.yes paid)).mk Within.literal)).mono (by omega)

end BitTape.Private.Source

/-! A path carries the consumed block and the exact suffix. Composition
is ordinary chronological concatenation, also for a suspended parent. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open BitYCost (Call)
open TreeIO (state)
open BitTape.Pair (Port)
variable {D : T} {B : Draw.Block Port}

theorem active_ne (x : T) : state x true Port.second≠[] := by nofun

/-- A run between two trampoline test positions, both with the loop flag set. -/
def Path (D : T) (B : Draw.Block Port) (x y : T) (w t : List Bool) :=
  ∃ u n, w=u++t ∧ (step D B).Travel .second (state x true) (state y true) u n

theorem Path.trans {x y z : T} {w t r : List Bool} (u : Path D B x y w t) (v : Path D B y z t r) :
    Path D B x z w r := by
  obtain ⟨a,i,e,h⟩ := u
  obtain ⟨b,j,f,k⟩ := v
  exact ⟨a++b,i+j,by simp only [e,f,List.append_assoc],h.trans k⟩

theorem idle {x y : T} {u v : ℕ} (r : Call scheduleCode x (.pair .nil .nil) u)
    (c : Call (commitCode D) (.pair .nil x) (.pair y (.bit true)) v) (w : List Bool) : Path D B x y w w :=
  ⟨[],_,rfl,(Suspend.idle B r c).travel (active_ne _)⟩

theorem enter {key value K : T} {n : ℕ} (h : Call D key value n) (w : List Bool) :
    Path D B (requestState key K) (dispatchState value K) w w :=
  idle (schedule_enter key K) (commit_enter h K) w

theorem depleted {req K : T} {raw alg cand room : ℕ} (h : raw=0 ∨ alg=0 ∨ cand=0) (w : List Bool) :
    Path D B (frameState (spec req raw alg cand room) K) (returnState failed K) w w :=
  idle (schedule_end req K h) (commit_empty D _ K) w

theorem trial {req K answer y : T} {raw alg cand room n j : ℕ} (r : 0<raw) (a : 0<alg) (b : 0<cand)
    {w t u : List Bool} (eq : w=u++t) (active : answer≠.nil)
    (h : B.Exec (state req true) (state answer false) u n)
    (go : Call planCode (.pair answer (.pair (spec req raw alg cand room) K)) y j) :
    Path D B (frameState (spec req raw alg cand room) K) y w t :=
  ⟨u,_,eq,(Suspend.go (schedule_trial req K r a b) h (commit_trial D active go)).travel (active_ne _)⟩

theorem kid {jobs K y : T} {n : ℕ} (h : Call kidsCode (.pair jobs K) y n) (w : List Bool) :
    Path D B (childrenState jobs K) y w w := idle (schedule_kids jobs K) (commit_kids D h) w

theorem back {out K y : T} {n : ℕ} (h : Call backCode (.pair out K) (.pair y (.bit true)) n) (w : List Bool) :
    Path D B (returnState out K) y w w := idle (schedule_back out K) (commit_back D h) w

theorem halt {key out : T} {w t : List Bool} (h : Path D B (requestState key .nil) (returnState out .nil) w t) :
    ∃ u n, w=u++t ∧ (program D B).Exec (state key true) (state out false) u n := by
  obtain ⟨u,n,eq,h⟩ := h
  have done := (Suspend.idle B (schedule_back out .nil) (commit_back D (back_done out))).travel
    (active_ne _)
  have r := (h.trans done).exit rfl
  rw [List.append_nil] at r
  have go := (TreeIO.one (boot key)).draw.seq r
  rw [List.nil_append] at go
  exact ⟨u,_,eq,go⟩

end BitTape.Private.Source

/-! Run ordered children with the same continuation as the source walk.
Short-circuit branches stop before dispatching a second child. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open BitYSource.Kids (Branch walk read)
open FifthSourceIncidence (pointSlope)
open TreeIO (state)
set_option maxHeartbeats 3900000
set_option maxRecDepth 27000
variable {N : ℕ} {D : T} {B : Draw.Block Pair.Port}

def prefixed (p : Word) : Outcome N Word → Outcome N Word
  | .failed => .failed
  | .factor d h => .factor d h
  | .row w => .row (p++w)

def Requests (D : T) (B : Draw.Block Pair.Port) (ctx : T) (f : Branch N) : Prop :=
  ∀ q (s : ZMod q) (_ : q.Prime) (_ : q.size≤3*N.size+1),
    ∀ w t (out : Outcome N Word), f q s w=some (out,t) → ∀ K,
      Path D B (requestState (childRequest ctx q s) K) (returnState (outTree out) K) w t

theorem children (req K : T) (a : Atom) (raw alg cand room : ℕ) (f : Branch N)
    (call : Requests D B req.left f) (qs : List ℕ) (m : ℕ) (acc : Word)
    (labels : ∀ q∈qs, q.Prime ∧ q.size≤3*N.size+1) (w t : List Bool) (o : Outcome N Word)
    (h : walk f a.point m qs w=some (o,t)) :
    Path D B (childrenState (waiting (spec req (raw+1) alg cand room) a qs m acc) K)
      (resumed (prefixed (a::acc) o) req K raw alg cand room) w t := by
  induction qs generalizing m w acc o t with
  | nil =>
    have h₀ : walk f a.point m [] w=some (.row [],w) := by cases m <;> rfl
    rw [h₀] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa only [prefixed,List.append_nil] using kid (D:=D) (B:=B) (kids_empty N req K a acc raw alg cand room m) w
  | cons q qs ih =>
    cases m with
    | zero =>
      change some (.failed,w)=some (o,t) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact kid (kids_empty_room N req K a acc raw alg cand room q qs) w
    | succ m =>
      rw [BitYSource.Kids.cons] at h
      have label := labels q List.mem_cons_self
      let d := spec req (raw+1) alg cand room
      let jobs := waiting d a qs m acc
      let ctx := req.left
      let pending := T.pair jobs K
      have doChild := kid (D:=D) (B:=B) (kids_enter d K a q m qs acc label.1.pos) w
      cases seen : read f a.point q w with
      | none => rw [seen] at h; contradiction
      | some x =>
        obtain ⟨z,s⟩ := x
        have child := call q (pointSlope q a.point) label.1 label.2 w s z seen pending
        have before := doChild.trans child
        rw [seen] at h
        cases z with
        | failed =>
          change some (.failed,s)=some (o,t) at h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact before.trans (back (back_bad (.failed : Outcome N Word) (by nofun) req K a acc raw alg cand room m qs) s)
        | factor d safe =>
          change some (.factor d safe,s)=some (o,t) at h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact before.trans (back (back_bad (.factor d safe : Outcome N Word) (by nofun) req K a acc raw alg cand room m qs) s)
        | row head =>
          change BitYPublic.mapReply (head++·) (walk f a.point m qs s)=some (o,t) at h
          rcases next : walk f a.point m qs s with _|⟨z,r⟩
          · rw [next] at h
            contradiction
          have tail := ih m (acc++head) (fun p hp=>labels p (List.mem_cons_of_mem _ hp)) s r z next
          have moved := back (D:=D) (B:=B) (back_row N d K a acc head m qs) s
          cases z <;> rw [next] at h
          all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          all_goals simpa only [BitYPublic.mapRow,prefixed,List.cons_append,List.append_assoc] using before.trans (moved.trans tail)

end BitTape.Private.Source

/-! One trial may suspend at a complete plan. The subsequent child
requests consume their own prefixes before the frame quota is updated. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open BitYSource.Rank (Request)
open SmallFactorStreamedTrials (Input)
open BitPrivateFrameInput (charge)
open TreeIO (state)
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000
variable {N : ℕ} {D : T} {B : Draw.Block Pair.Port}

def after (req K : T) (raw alg cand room : ℕ) (z : Result N Unit) :=
  if z.outcome.failedFlag then frameState (spec req raw (alg-(charge z).algebraic) (cand-(charge z).candidates) room) K
  else returnState (outTree z.outcome) K

def TrialExec (B : Draw.Block Pair.Port) (ctx : T) (r : Request N) (l : Bool) (once : Input (Result N Unit)) : Prop :=
  ∀ {w t : List Bool} {z : Result N Unit}, once w=some (z,t) →
    ∃ (p : Trial.Plan) (u s : List Bool) (n : ℕ), w=u++s ∧ Trial.finish l r p s=some (z,t) ∧
      (∀ q∈Trial.labels p,q.Prime ∧ q.size≤3*N.size+1) ∧
      B.Exec (state (Trial.request ctx r) true) (state (Trial.tree p) false) u n

theorem trial_exact {ctx : T} {r : Request N} {l : Bool} {once : Input (Result N Unit)}
    (law : TrialExec B ctx r l once) (kids : Requests D B ctx r.params.child)
    (K : T) (raw alg cand : ℕ) {w t : List Bool} {ev : Result N Unit}
    (hit : once w=some (ev,t)) :
    let req := Trial.request ctx r
    let room := r.params.room
    Path D B (frameState (spec req (raw+1) (alg+1) (cand+1) room) K)
      (after req K raw (alg+1) (cand+1) room ev) w t := by
  let req := Trial.request ctx r
  let room := r.params.room
  obtain ⟨p,u,s,n,eq,read,labels,run⟩ := law hit
  cases p with
  | early a =>
    change some (declined N a,s)=some (ev,t) at read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
    have go := trial (D:=D) (B:=B) (K:=K) (room:=room) (Nat.succ_pos raw) (Nat.succ_pos alg) (Nat.succ_pos cand)
      eq (by nofun : Trial.tree (.early a) ≠ .nil) run (plan_early N K req raw (alg+1) (cand+1) room a)
    cases a <;> exact go
  | run a qs =>
    have source := read
    change (BitYPublic.mapReply (fun ws=>a::ws) (BitYSource.Kids.walk r.params.child a.point room qs s)).map
      (fun z=>(BitYSource.Point.won l z.1,z.2))=some (ev,t) at source
    cases hs : BitYSource.Kids.walk r.params.child a.point room qs s with
    | none => rw [hs] at source; contradiction
    | some result =>
      obtain ⟨out,tail⟩ := result
      have eq' : some (BitYSource.Point.won l (prefixed [a] out),tail)=some (ev,t) := by
        rw [hs] at source
        cases out <;> exact source
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq')
      have go := trial (D:=D) (B:=B) (K:=K) (room:=room) (Nat.succ_pos raw) (Nat.succ_pos alg) (Nat.succ_pos cand)
        eq (by nofun : Trial.tree (.run a qs) ≠ .nil) run (plan_run K a qs req (raw+1) (alg+1) (cand+1) room)
      have child := children (D:=D) (B:=B) req K a raw (alg+1) (cand+1) room r.params.child kids qs room [] labels s tail out hs
      cases out <;> exact go.trans child

theorem frame_path {ctx : T} {r : Request N} {l : Bool} {once : Input (Result N Unit)}
    (law : TrialExec B ctx r l once) (kids : Requests D B ctx r.params.child)
    (K : T) (raw alg cand : ℕ) {w t : List Bool} {o : Outcome N Word}
    (hit : BitYSource.Frame.run once raw alg cand w=some (o,t)) :
    Path D B (frameState (frame ctx r raw alg cand) K) (returnState (outTree o) K) w t := by
  let req := Trial.request ctx r
  let room := r.params.room
  induction raw generalizing alg cand w with
  | zero =>
    change some (.failed,w)=some (o,t) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact depleted (req:=req) (K:=K) (room:=room) (.inl rfl) w
  | succ raw ih =>
    cases alg with
    | zero =>
      change some (.failed,w)=some (o,t) at hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact depleted (req:=req) (K:=K) (room:=room) (.inr (.inl rfl)) w
    | succ alg =>
      cases cand with
      | zero =>
        change some (.failed,w)=some (o,t) at hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact depleted (req:=req) (K:=K) (room:=room) (.inr (.inr rfl)) w
      | succ cand =>
        rw [BitYSource.Frame.again] at hit
        rcases e : once w with _|⟨ev,s⟩
        · simp only [e,BitYSource.Frame.next] at hit
          contradiction
        have pay := trial_exact (D:=D) law kids K raw alg cand e
        by_cases bad : ev.outcome.failedFlag=true
        · simp only [e,BitYSource.Frame.next,ite_eq_left bad] at hit
          have tail := ih _ _ hit
          exact (by simpa only [after,ite_eq_left bad] using pay :
            Path D B (frameState (spec req (raw+1) (alg+1) (cand+1) room) K)
              (frameState (spec req raw (alg+1-(charge ev).algebraic) (cand+1-(charge ev).candidates) room) K) w s).trans tail
        · simp only [e,BitYSource.Frame.next,ite_eq_right bad] at hit
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          exact (by simpa only [frame,after,ite_eq_right bad] using pay)

end BitTape.Private.Source

/-! Reenter scheduled source frames at smaller depth. The fixed physical
machine uses its explicit continuation even when the depth is input-dependent. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open BitYCost (Call)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitYSource.Rank (Request)
open FifthRecursiveSourceTransaction (Result)
open SmallFactorStreamedTrials (Input)
open TreeIO (state)
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

structure Driver (N : ℕ) (ι : Type) (D : T) (B : Draw.Block Pair.Port) where
  key : ι→T
  rank : ι→ℕ
  dispatch : ι→Dispatched N
  read : ι→Input (Outcome N Word)
  mode : ι→Bool
  once : ι→Request N→Input (Result N Unit)
  child : ι→(q : ℕ)→ZMod q→ι
  dispatch_call : ∀ i, ∃ n, Call D (key i) (dispatchTree (dispatch i)) n
  resume : ∀ i, read i = invoke (dispatch i) (once i)
  trial : ∀ i ctx r raw alg cand, dispatch i=.frame ctx r raw alg cand → TrialExec B ctx r (mode i) (once i r)
  child_key : ∀ i ctx r raw alg cand, dispatch i=.frame ctx r raw alg cand →
    ∀ q (s : ZMod q), q.Prime → q.size≤3*N.size+1 → key (child i q s)=childRequest ctx q s
  child_read : ∀ i ctx r raw alg cand, dispatch i=.frame ctx r raw alg cand →
    ∀ q (s : ZMod q), q.Prime → q.size≤3*N.size+1 → read (child i q s)=r.params.child q s
  child_rank : ∀ i ctx r raw alg cand, dispatch i=.frame ctx r raw alg cand →
    ∀ q (s : ZMod q), q.Prime → q.size≤3*N.size+1 → rank (child i q s)<rank i

variable {N : ℕ} {ι : Type} {D : T} {B : Draw.Block Pair.Port}

theorem Driver.run (C : Driver N ι D B) (i : ι) :
    ∀ {w t : List Bool} {z : Outcome N Word}, C.read i w=some (z,t) → ∀ K,
      Path D B (requestState (C.key i) K) (returnState (outTree z) K) w t := by
  induction i using (measure C.rank).wf.induction with
  | h i ih =>
    intro w t z eq K
    obtain ⟨n,h⟩ := C.dispatch_call i
    rw [C.resume i] at eq
    cases wh : C.dispatch i with
    | failed =>
      rw [wh] at eq h
      change some (.failed,w)=some (z,t) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact enter h w
    | empty =>
      rw [wh] at eq h
      change some (.row [],w)=some (z,t) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact enter h w
    | frame ctx r a b c =>
      rw [wh] at eq h
      have tr : TrialExec B ctx r (C.mode i) (C.once i r) := C.trial i ctx r a b c wh
      have child : Requests D B ctx r.params.child := by
        intro q s prime fit w t out hr stack
        let j := C.child i q s
        have lower : C.rank j<C.rank i := C.child_rank i ctx r a b c wh q s prime fit
        rw [←C.child_read i ctx r a b c wh q s prime fit] at hr
        have p := ih j lower hr stack
        rw [C.child_key i ctx r a b c wh q s prime fit] at p
        exact p
      exact (enter h w).trans (frame_path tr child K a b c eq)

theorem Driver.exec (C : Driver N ι D B) (i : ι) {w t : List Bool} {z : Outcome N Word}
    (hit : C.read i w=some (z,t)) :
    ∃ u n, w=u++t ∧ (program D B).Exec (state (C.key i) true) (state (outTree z) false) u n :=
  halt (C.run i hit .nil)

theorem trial_callback {entry ctx : T} {r : Request N} {l : Bool} {M d : ℕ}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (h : Trial.Spec entry B d l) (ok : Trial.Ok entry ctx r M) : TrialExec B ctx r l (r.trial rh grh l) := by
  intro w t z wh
  obtain ⟨p,u,s,eq,answer,labels,_,call⟩ := h rh grh ok wh
  exact ⟨p,u,s,_,eq,answer,labels,call⟩

end BitTape.Private.Source
#print axioms BitTape.Private.Source.Driver.exec
