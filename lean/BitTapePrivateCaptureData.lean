module

public import BitTapePrivateLog
public import BitTapeDFSLoop
public import BitYPrivateCaptureBudget
public import BitYVisitLookup

@[expose] public section

/-! Store the private clock and reversed chronological logs on disjoint
ports. Only the short counter packet moves on an ordinary slot. -/
noncomputable section
namespace BitTape.Private
inductive Port where
  | context | start | factor | obs | kept | scalars | exit
  | loop | localState | request | aux | flag
  deriving DecidableEq

instance : Fintype Port := ⟨{.context,.start,.factor,.obs,.kept,.scalars,.exit,.loop,.localState,.request,.aux,.flag},by intro i; cases i <;> simp⟩

namespace Capture
open BitXCode (T num)
open BitYPrivate (pairCodeTree rowTree)
open MainPrivateScreenScan (Counts Caps)
open PrivateChronological (Row)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open TreeIO (tape)
open BitTape.Compact (bin)

structure Books where
  obs : List Cell
  kept : List Cell
  scalars : List Cell
  deriving DecidableEq

def Books.blank : Books := ⟨[],[],[]⟩
def Books.reverse (x : Books) : Books := ⟨x.obs.reverse,x.kept.reverse,x.scalars.reverse⟩
def Books.cells (x : Books) := x.obs.length+x.kept.length+x.scalars.length

def Books.add (x y : Books) : Books := ⟨y.obs++x.obs,y.kept++x.kept,y.scalars++x.scalars⟩

def pack {N : ℕ} (obs : List (ℕ×ℕ)) (kept : List (ℕ×Records)) (scalars : List (ℕ×PrivateChronological.Row N)) : Books :=
  ⟨(Log.obs obs).reverse,(Log.kept kept).reverse,(Log.scalars scalars).reverse⟩

def bump {N : ℕ} (b : ℕ) (row : PrivateChronological.Row N) (keep : Option Records) : Books :=
  pack [(b,row.endpoint.a)] ((keep.map (fun x=>(b,x))).toList) [(b,row)]

def counts (c : Counts) : T := .pair (BitYVisit.reader c.visits) (.pair (num c.launches) (.pair (num c.rows) .nil))
def config (caps : Caps) : T := .pair (BitYVisit.reader caps.visits) (.pair (num caps.launches) (num caps.rows))

def packet (N : ℕ) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) : T :=
  .pair (num N) (.pair (pairCodeTree I) (.pair (config cap) (.pair (num h) (.pair (num b) (counts c)))))

def bank (ctx : T) (start d active flag loc req aux status : List Cell) (L : Books) : Store Port Cell
  | .context => tape ctx
  | .start => start
  | .factor => d
  | .obs => L.obs
  | .kept => L.kept
  | .scalars => L.scalars
  | .exit => status
  | .loop => active
  | .localState => loc
  | .request => req
  | .aux => aux
  | .flag => flag

def live (N : ℕ) (ctx : T) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) (L : Books) :=
  bank ctx (bin I.a) [] (bin 1) [] (tape (packet N I cap h b c)) [] [] [] L

def closed (ctx : T) (I : PairCode) (d status : List Cell) (L : Books) :=
  bank ctx (bin I.a) d [] [] [] [] [] status L

def resultBooks {N : ℕ} (L : Books) : ReachedPublicCursor.Private N → Books
  | .returned obs kept _ scalars => L.add (pack obs kept scalars)
  | _ => L

def terminal {N : ℕ} (ctx : T) (I : PairCode) (L : Books) (out : ReachedPublicCursor.Private N) :=
  let data := resultBooks L out
  match out with
  | .factor d _ | .returned _ _ (.factor ⟨d,_⟩) _ => closed ctx I (bin d) [.bit false] data
  | .returned _ _ .rows _ => closed ctx I [] [.bit true] data
  | _ => closed ctx I [] [] data

theorem books_prepend {N : ℕ} (L : Books) (b : ℕ) (r : PrivateChronological.Row N) (keep : Option Records)
    (obs : List (ℕ×ℕ)) (kept : List (ℕ×Records)) (scalars : List (ℕ×PrivateChronological.Row N)) (why : MainPrivateStoppedDriver.Halt N) :
    resultBooks (L.add (bump b r keep)) (.returned obs kept why scalars) =
      resultBooks L (PrivateChronologicalLinear.prepend b (fun _=>keep) r (.returned obs kept why scalars)) := by
  cases keep <;> simp [resultBooks,bump,pack,Books.add,PrivateChronologicalLinear.prepend,
    Log.obs,Log.kept,Log.scalars,List.reverse_append,List.append_assoc]

/-! A direct terminal only exports the factor tape. Its earlier log
cells can remain on their own inaccessible tapes. -/
def retainedTerminal {N : ℕ} (ctx : T) (I : PairCode) (L : Books) (out : ReachedPublicCursor.Private N) : Store Port Cell → Prop :=
  match out with
  | .factor d _ => fun m=>∃ saved, m=closed ctx I (bin d) [.bit false] saved
  | .exhausted _ => fun m=>∃ saved, m=closed ctx I [] [] saved
  | .returned .. => fun m=>m=terminal ctx I L out

theorem terminal_of {N : ℕ} (ctx : T) (I : PairCode) (L : Books) (o : ReachedPublicCursor.Private N) :
    retainedTerminal ctx I L o (terminal ctx I L o) := by cases o <;> first | exact ⟨L,rfl⟩ | rfl

theorem terminal_prepend {N : ℕ} (ctx : T) (I : PairCode) (L : Books) (b : ℕ)
    (row : PrivateChronological.Row N) (keep : Option Records) (out : ReachedPublicCursor.Private N) (m : Store Port Cell)
    (r : retainedTerminal ctx I (L.add (bump b row keep)) out m) :
    retainedTerminal ctx I L (PrivateChronologicalLinear.prepend b (fun _=>keep) row out) m := by
  cases out with
  | factor d seen => exact r
  | exhausted seen => exact r
  | returned obs kept why sc =>
    change m=terminal ctx I (L.add (bump b row keep)) (.returned obs kept why sc) at r
    have e := books_prepend L b row keep obs kept sc why
    cases why <;> cases keep <;> simpa only [retainedTerminal,terminal,PrivateChronologicalLinear.prepend,e] using r

theorem terminal_stop {N : ℕ} (ctx : T) (I : PairCode) (L : Books)
    (out : ReachedPublicCursor.Private N) {m : Store Port Cell} (h : retainedTerminal ctx I L out m) : m .loop=[] := by
  cases out with
  | factor | exhausted => obtain ⟨_,rfl⟩ := h; rfl
  | returned x y why z =>
    subst m
    cases why with
    | factor d => cases d; rfl
    | rows | exhaustion | invalidNorm => rfl

end Capture
end BitTape.Private
