module

public import BitTapePrivateCaptureClass
public import BitTapePrivateCaptureLoop
public import BitTapePrivateRawPair

@[expose] public section

/-! Four short work tracks run one TreeIO block. Chronological books,
the shared norm and the cache are outside the mapped tracks. -/
noncomputable section
namespace BitTape.Private.Capture
open BitXCode (T num)
open TreeIO (width tape)
open BitTape.Compact (bin)
open BitYCost (Call Within)

def localPorts : Pair.Port→Port
  | .x => .localState
  | .arg => .request
  | .first => .aux
  | .second => .flag

def localLink := Private.link localPorts (by intro i j eq; cases i <;> cases j <;> cases eq <;> rfl)

theorem local_run {P : Draw.Block Pair.Port} {m e : Store Port Cell} {x y : T} {u : List Bool} {n : ℕ}
    (h : P.Exec (TreeIO.state x true) (TreeIO.state y false) u n)
    (mi : m .localState=tape x) (ma : m .request=[]) (mf : m .aux=[]) (ms : m .flag=bin 1)
    (ei : e .localState=tape y) (ea : e .request=[]) (ef : e .aux=[]) (es : e .flag=[])
    (same : ∀ i,i≠.localState → i≠.request → i≠.aux → i≠.flag → m i=e i) :
    (localLink.drawSub P).Exec m e u n := by
  apply localLink.drawRun h
  · intro i
    cases i <;> symm <;> assumption
  · intro i
    cases i <;> symm <;> assumption
  · intro i missing
    apply same
    all_goals intro eq; subst i; cases missing

def stageFlag (dst : Port) (_ : View Port Cell) (i : Port) : Cmd Cell :=
  if i=dst then .push (.bit true) else .stay

def activate (dst : Port) := Order.Control.one (stageFlag dst)

theorem activate_exec {m e : Store Port Cell} (dst : Port)
    (out : e dst=.bit true::m dst) (same : ∀ i,i≠dst → m i=e i) :
    (activate dst).Exec m e 1 := by
  apply Order.Control.exec
  intro i
  by_cases eq : i=dst
  · subst i; simpa only [stageFlag,ite_true,Cmd.act] using out.symm
  · simpa only [stageFlag,ite_eq_right eq,Cmd.act] using same i eq

def sourcePair : T := .pair (.mk .arg (.literal (.bit true))) .nil

theorem sourcePair_run (x : T) :
    Call sourcePair x (.pair x (.bit true)) 4 := Call.body (Within.arg.mk Within.literal)

end BitTape.Private.Capture

/-! Read the short cache packet without moving any accumulated book.
The paired view is reclaimed after this slot. -/
namespace BitTape.Private.Capture
open BitXCode (T)
open TreeIO (width tape)
open BitTape.Compact (bin)

def contextPorts : Pair.Port→Port
  | .x => .context
  | .arg => .request
  | .first => .aux
  | .second => .flag

def contextLink := Private.link contextPorts (by intro i j eq; cases i <;> cases j <;> cases eq <;> rfl)

def augment := (Block.copy Port.localState Port.aux (by decide)).seq
  ((Move.turn Port.aux Port.request (by decide)).seq ((contextLink.subcall (Query.block sourcePair)).seq
    ((Block.clear Port.localState).seq (Block.move Port.aux Port.localState (by decide)))))

def augmentPrice (ctx x : T) :=
  5*width x+4*width (.pair x ctx)+Query.fee sourcePair ctx x (.pair x ctx) true 4+20

theorem augment_exec (ctx x : T) (start d act status : List Cell) (L : Books) :
    augment.Exec (bank ctx start d act [] (tape x) [] [] status L)
      (bank ctx start d act (bin 1) (tape (.pair x ctx)) [] [] status L) (augmentPrice ctx x) := by
  let m := bank ctx start d act [] (tape x) [] [] status L
  let s := bank ctx start d act [] (tape x) [] (tape x) status L
  let t := bank ctx start d act [] (tape x) (tape x).reverse [] status L
  let v := bank ctx start d act (bin 1) (tape x) [] (tape (.pair x ctx)) status L
  let z := bank ctx start d act (bin 1) [] [] (tape (.pair x ctx)) status L
  let e := bank ctx start d act (bin 1) (tape (.pair x ctx)) [] [] status L
  have old : (Block.copy Port.localState Port.aux (by decide)).Exec m s (3*(tape x).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl
      (by intro i no; cases i <;> first | rfl | exact (no rfl).elim)
  have turn : (Move.turn Port.aux Port.request (by decide)).Exec s t ((tape x).length+1) :=
    Move.turn_exec _ _ (by decide) rfl rfl rfl (by simp [t,s,bank])
      (by intro i no1 no2; cases i <;> first | rfl | exact (no1 rfl).elim | exact (no2 rfl).elim)
  have query := contextLink.subrun (m:=t) (s:=v) (Query.exec (h:=ctx) (x:=x) (sourcePair_run (.pair x ctx)))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i miss; cases i <;> first | rfl | cases miss)
  have clear : (Block.clear Port.localState).Exec v z ((tape x).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i no; cases i <;> first | rfl | exact (no rfl).elim)
  have move : (Block.move Port.aux Port.localState (by decide)).Exec z e (4*(tape (.pair x ctx)).length+7) :=
    Block.move_exec _ _ (by decide) rfl rfl rfl rfl
      (by intro i a b; cases i <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim)
  refine (old.seq (turn.seq (query.seq (clear.seq move)))).mono ?_
  simp only [augmentPrice,TreeIO.tape_len]
  omega

end BitTape.Private.Capture

/-! Push each private record in reverse onto its log and rewind only
once at the public hand-off. -/
namespace BitTape.Private.Capture
open BitXCode (T num)
open TreeIO (tape width)
open BitTape.Compact (bin)

def marker (i : Port) (_ : View Port Cell) (j : Port) : Cmd Cell :=
  if i=j then .push .last else .stay

def emit (i : Port) (ne : Port.request≠i) :=
  (Move.turn Port.request i ne).seq (Order.Control.one (marker i))

theorem emit_exec (i : Port) (ne : Port.request≠i) {s e : Store Port Cell} (b : ℕ) (p : T)
    (h : s .request=tape (.pair (num b) p)) (clear : e .request=[])
    (out : e i=(Log.item b p).reverse++s i) (hold : ∀ j,j≠.request → j≠i → s j=e j) :
    (emit i ne).Exec s e (width (.pair (num b) p)+3) := by
  let u : Store Port Cell := fun j=>if j=Port.request then [] else
    if j=i then (tape (.pair (num b) p)).reverse++s i else s j
  have hop : (Move.turn Port.request i ne).Exec s u ((tape (.pair (num b) p)).length+1) :=
    Move.turn_exec _ _ ne h rfl (by simp [u]) (by simp [u,Ne.symm ne]) (by intro j a b; simp [u,a,b])
  have push : (Order.Control.one (marker i)).Exec u e 1 := by
    apply Order.Control.exec
    intro j
    by_cases a : j=i
    · subst j
      simp only [u,Ne.symm ne,ite_false,ite_true,marker,Cmd.act,Log.item,List.reverse_append,List.reverse_singleton,
        List.cons_append,List.nil_append] at out ⊢
      exact out.symm
    · by_cases q : j=.request
      · subst j
        simp [marker,u,Ne.symm ne,clear,Cmd.act]
      · have eq := hold j q a
        simpa only [marker,Ne.symm a,ite_eq_right q,ite_false,u,Cmd.act,ite_eq_right a] using eq
  refine (hop.seq push).mono ?_
  rw [TreeIO.tape_len]

/-- Rewind exactly one book at the phase boundary. -/
def flip (i : Port) (ne : i≠.request) :=
  (Move.turn i .request ne).seq (Block.move Port.request i ne.symm)

theorem flip_exec (i : Port) (ne : i≠.request) {m e : Store Port Cell} (empty : m .request=[])
    (done : e .request=[]) (out : e i=(m i).reverse) (same : ∀ j,j≠i → j≠.request → m j=e j) :
    (flip i ne).Exec m e (5*(m i).length+9) := by
  let t : Store Port Cell := fun j=>if j=i then [] else if j=.request then (m i).reverse else m j
  have a : (Move.turn i Port.request ne).Exec m t ((m i).length+1) :=
    Move.turn_exec _ _ ne rfl empty (by simp [t]) (by simp [t,ne.symm]) (by intro j x y; simp [t,x,y])
  have b : (Block.move Port.request i ne.symm).Exec t e (4*((m i).reverse).length+7) :=
    Block.move_exec _ _ ne.symm (by simp [t,ne.symm]) (by simp [t]) done out
      (by intro j p q; simpa [t,p,q] using same j q p)
  refine (a.seq b).mono ?_
  rw [List.length_reverse]
  omega

def bookRewind := (flip .obs (by decide)).seq ((flip .kept (by decide)).seq (flip .scalars (by decide)))

theorem rewind_exec (ctx : T) (start d active flag loc aux status : List Cell) (L : Books) :
    bookRewind.Exec (bank ctx start d active flag loc [] aux status L)
      (bank ctx start d active flag loc [] aux status L.reverse) (5*L.cells+29) := by
  let m := bank ctx start d active flag loc [] aux status L
  let t := bank ctx start d active flag loc [] aux status ⟨L.obs.reverse,L.kept,L.scalars⟩
  let s := bank ctx start d active flag loc [] aux status ⟨L.obs.reverse,L.kept.reverse,L.scalars⟩
  let e := bank ctx start d active flag loc [] aux status L.reverse
  have a := flip_exec .obs (by decide) (m:=m) (e:=t) rfl rfl rfl
    (by intro j x y; cases j <;> first | rfl | exact (x rfl).elim)
  have b := flip_exec .kept (by decide) (m:=t) (e:=s) rfl rfl rfl
    (by intro j x y; cases j <;> first | rfl | exact (x rfl).elim)
  have c := flip_exec .scalars (by decide) (m:=s) (e:=e) rfl rfl rfl
    (by intro j x y; cases j <;> first | rfl | exact (x rfl).elim)
  refine (a.seq (b.seq c)).mono ?_
  simp only [Books.cells,m,t,s,bank]
  omega

end BitTape.Private.Capture

/-! Prepare and emit one local record into a retained book. The long
books are never operands of a tree call. -/
noncomputable section
namespace BitTape.Private.Capture
open BitXCode (T num)
open BitYCost (Call)
open TreeIO (state width tape)
open BitTape.Compact (bin)

def recordPorts : Link Pair.Port Port where
  toSlot
    | .x => some .request
    | .second => some .flag
    | _ => none
  fromSlot
    | .request => some .x
    | .flag => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def recordDraft (code : T) := (Block.copy Port.localState .request (by decide)).seq
  ((activate .flag).seq (recordPorts.subcall (TreeIO.body code)))

def recordPrice (code x y : T) (on : Bool) (n : ℕ) :=
  3*width x+7+TreeIO.bill code x y on n

theorem record_draft {code x y : T} {on : Bool} {n : ℕ}
    (call : Call code x (.pair y (.bit on)) n)
    (ctx : T) (start d act status : List Cell) (L : Books) :
    (recordDraft code).Exec (bank ctx start d act [] (tape x) [] [] status L)
      (bank ctx start d act (bin on.toNat) (tape x) (tape y) [] status L) (recordPrice code x y on n) := by
  let m := bank ctx start d act [] (tape x) [] [] status L
  let s := bank ctx start d act [] (tape x) (tape x) [] status L
  let t := bank ctx start d act (bin 1) (tape x) (tape x) [] status L
  let e := bank ctx start d act (bin on.toNat) (tape x) (tape y) [] status L
  have a : (Block.copy Port.localState Port.request (by decide)).Exec m s (3*(tape x).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl
      (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have b := activate_exec (m:=s) (e:=t) .flag rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have c := recordPorts.subrun (m:=t) (s:=e) (TreeIO.one call) (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)
  refine (a.seq (b.seq c)).mono ?_
  simp only [recordPrice,TreeIO.tape_len]
  omega

end BitTape.Private.Capture


#print axioms BitTape.Private.Capture.rewind_exec
