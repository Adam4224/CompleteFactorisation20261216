module

public import BitPrivateCapture
public import BitYPrePrimitives
public import BitXCodeInt
public import BitXCodeZMod
public import BitYPreAuto
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Constant-size private chronology updates. A new observation, row,
or tested slot links to the returned tail rather than copying it. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (Row)
open PrivateChronologicalLinear (prepend)
open PrivateWordProduct (Records)
open MainPrivateScreenScan (Exhaustion)
open MainPrivateStoppedDriver (Halt)

set_option maxRecDepth 12000

def listTree {A : Type*} (enc : A → T) (l : List A) : T :=
  l.foldr (fun a t => .pair (enc a) t) .nil

def pairTree {A B : Type*} (l : A → T) (r : B → T) (p : A×B) : T :=
  .pair (l p.1) (r p.2)

def pairCodeTree (p : PairCode) : T :=
  .pair (num p.a) (.pair (integer p.r) .nil)

def rowTree {N : ℕ} (r : Row N) : T :=
  .pair (pairCodeTree r.endpoint) (.pair (residue N r.scalar) .nil)

def exhaustionTree : Exhaustion → T
  | .raw => .pair (.tag 0) .nil
  | .visit i => .pair (.tag 1) (.pair (num i.val) .nil)
  | .launch => .pair (.tag 2) .nil

def haltTree {N : ℕ} : Halt N → T
  | .rows => .pair (.tag 0) .nil
  | .exhaustion reason => .pair (.tag 1) (.pair (exhaustionTree reason) .nil)
  | .invalidNorm => .pair (.tag 2) .nil
  | .factor d => .pair (.tag 3) (.pair (num d.val) .nil)

def privateTree {N : ℕ} (rows : Records → T) : ReachedPublicCursor.Private N → T
  | .factor d seen => .pair (.tag 0) (.pair (num d) (.pair (listTree num seen) .nil))
  | .exhausted seen => .pair (.tag 1) (.pair (listTree num seen) .nil)
  | .returned obs keep halt raw => .pair (.tag 2)
    (.pair (listTree (pairTree num num) obs) (.pair (listTree (pairTree num rows) keep)
      (.pair (haltTree halt) (.pair (listTree (pairTree num rowTree) raw) .nil))))

def captureTape {N : ℕ} (rows : Records → T) (r : Option (ReachedPublicCursor.Private N) × List Bool) : T :=
  .pair (match r.1 with | none => .nil | some x => .pair (privateTree rows x) .nil) (.bits r.2)

def retainedTree (enc : Records → T) : Option Records → T
  | none => .nil
  | some a => .pair (enc a) .nil

def prependBody : T :=
  let opt := T.fst .arg
  let value := T.fst opt
  let data := T.snd value
  let tag := T.fst value
  let b := T.fst .outer
  let row := T.fst (.snd .outer)
  let keep := T.snd (.snd .outer)
  let norm := T.fst (.fst row)
  let factor := T.mk (.literal (.tag 0)) (.mk (.fst data) (.mk (.mk b (.fst (.snd data))) (.literal .nil)))
  let exhausted := T.mk (.literal (.tag 1)) (.mk (.mk b (.fst data)) (.literal .nil))
  let obs := T.mk (.mk b norm) (.fst data)
  let oldKeep := T.fst (.snd data)
  let kept := T.branch keep oldKeep (.mk (.mk b (.fst keep)) oldKeep)
  let reason := T.fst (.snd (.snd data))
  let oldRows := T.fst (.snd (.snd (.snd data)))
  let scalars := T.mk (.mk b row) oldRows
  let success := T.mk (.literal (.tag 2)) (.mk obs (.mk kept (.mk reason (.mk scalars (.literal .nil)))))
  let updated := T.branch tag factor (.branch (.snd tag) exhausted success)
  .branch opt .arg (.mk (.mk updated (.literal .nil)) (.snd .arg))

def prependParams {N : ℕ} (rows : Records → T) (b : ℕ) (keep : Option Records) (row : Row N) : T :=
  .pair (num b) (.pair (rowTree row) (retainedTree rows keep))

def prependReply {N : ℕ} (b : ℕ) (keep : Option Records) (row : Row N)
    (r : Option (ReachedPublicCursor.Private N) × List Bool) :=
  (r.1.map (prepend b (fun _ => keep) row),r.2)

theorem prepend_counted {N : ℕ} (rows : Records → T) (b : ℕ) (keep : Option Records) (row : Row N)
    (r : Option (ReachedPublicCursor.Private N) × List Bool) :
    Within prependBody (.pair (captureTape rows r) (.pair prependBody (prependParams rows b keep row)))
      (captureTape rows (prependReply b keep row r)) 190 := by
  obtain ⟨out,t⟩ := r
  cases out with
  | none => exact (Within.no Within.arg.left Within.arg).mono (by decide)
  | some out =>
    cases out with
    | factor d seen =>
      let env := T.pair (captureTape (N := N) rows (some (.factor d seen),t)) (.pair prependBody (prependParams rows b keep row))
      exact (within_eval% prependBody at env using []).mono (by decide)
    | exhausted seen =>
      let env := T.pair (captureTape (N := N) rows (some (.exhausted seen),t)) (.pair prependBody (prependParams rows b keep row))
      exact (within_eval% prependBody at env using []).mono (by decide)
    | returned obs saved why raw =>
      cases keep with
      | none =>
        let env := T.pair (captureTape rows (some (.returned obs saved why raw),t)) (.pair prependBody (prependParams rows b none row))
        exact (within_eval% prependBody at env using []).mono (by decide)
      | some got =>
        let env := T.pair (captureTape rows (some (.returned obs saved why raw),t)) (.pair prependBody (prependParams rows b (some got) row))
        exact (within_eval% prependBody at env using []).mono (by decide)

end BitYPrivate
