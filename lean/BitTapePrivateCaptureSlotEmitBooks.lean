module

public import BitTapePrivateCaptureSlotEmitData

@[expose] public section

/-! The packet tag selects exactly which records appear on each of
the three logs. A reversal applies only to the newly inserted item. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call Within)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open PrivateChronological (Row)
open BitYPrivate (rowTree pairCodeTree)
open BitTape.Compact (bin)
open BitYFeasible (Small)
open TreeIO (width tape state frame)
open Rational.Branch (choose_yes choose_no)
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option autoImplicit false
variable {N h b W : ℕ} {I : PairCode} {ctx x : T} {cap : Caps} {c : Counts} {L : Books}

def batch (obs kept row : Item) : Books := ⟨event obs,event kept,event row⟩
def bookFee (W : ℕ) := draftFee obsCode W+1+(draftFee keptCode W+1+draftFee scalarCode W)

theorem book_poly : Small id bookFee :=
  ((draft_small obsCode).add (.const 1)).add (((draft_small keptCode).add (.const 1)).add (draft_small scalarCode))

theorem write {a k s : Item} (fit : width x ≤ W) (ha : space W a) (hk : space W k) (hs : space W s)
    (ca : Call obsCode x (response a) 120) (ck : Call keptCode x (response k) 120)
    (cs : Call scalarCode x (response s) 120) (ctx : T) (I : PairCode) (L : Books) :
    books.Exec (before ctx I x L) (before ctx I x (L.add (batch a k s))) (bookFee W) := by
  let u : Books := ⟨event a++L.obs,L.kept,L.scalars⟩
  let v : Books := ⟨event a++L.obs,event k++L.kept,L.scalars⟩
  have i := draft_exec (i:=.obs) (ne:=by decide) (ctx:=ctx) (I:=I) (L:=L) (J:=u) fit ca ha rfl
    (by intro j ne; cases j <;> first | rfl | cases (ne rfl)) (.inl rfl)
  have j := draft_exec (i:=.kept) (ne:=by decide) (ctx:=ctx) (I:=I) (L:=u) (J:=v) fit ck hk rfl
    (by intro j ne; cases j <;> first | rfl | cases (ne rfl)) (.inr (.inl rfl))
  have z := draft_exec (i:=.scalars) (ne:=by decide) (ctx:=ctx) (I:=I) (L:=v) (J:=L.add (batch a k s))
    fit cs hs rfl (by intro j ne; cases j <;> first | rfl | cases (ne rfl)) (.inr (.inr rfl))
  exact i.seq (j.seq z)

theorem unwritten {n : ℕ} (q : n≤2) (old data : T)
    (fit : width (closed old (.tag n) data)≤W) (ctx : T) (I : PairCode) (L : Books) :
    books.Exec (before ctx I (closed old (.tag n) data) L)
      (before ctx I (closed old (.tag n) data) L) (bookFee W) := by
  let z := closed old (.tag n) data
  have v : (T.tag n).right.right.right=.nil := by interval_cases n <;> rfl
  have bound (e : T) : Within T.arg.fst.snd.snd.snd (.pair z e) .nil 6 := by
    rw [←v]
    exact Within.arg.left.snd.snd.snd
  have skip (a : Bool) : Call (.pair (sampleRecord a) .nil) z (response none) 120 := by
    apply Call.body
    exact ((bound _).no (Within.literal (y:=.pair .nil .nil))).mono (by decide)
  have no : Call keptCode z (response none) 120 := by
    apply Call.body
    exact ((bound _).snd.no ((bound _).no (Within.literal (y:=.pair .nil .nil)))).mono (by decide)
  exact write (a:=none) (k:=none) (s:=none) fit trivial trivial trivial (skip false) no (skip true) ctx I L

def retained (b : ℕ) : Option Records → Item
  | none => none
  | some r => some (b,Log.recordsTree r)

theorem append_eq (b : ℕ) (row : PrivateChronological.Row N) (keep : Option Records) :
    batch (some (b,num row.endpoint.a)) (retained b keep) (some (b,rowTree row))=bump b row keep := by
  cases keep <;> simp [bump,pack,batch,retained,event,Log.obs,Log.kept,Log.scalars]

def Appended (x : T) (b : ℕ) (r : PrivateChronological.Row N) (k : Option Records) : Prop :=
  ∀ (W : ℕ), width x≤W → ∀ ctx I L,
    books.Exec (before ctx I x L) (before ctx I x (L.add (bump b r k))) (bookFee W)

theorem reached {row : PrivateChronological.Row N} {k : Option Records} {d v : T}
    (press : ∀ e : T, Within T.arg.fst.snd.snd.snd (.pair x e) (.pair d v) 6)
    (rank : ∀ e : T, Within (pB T.arg.snd.snd) (.pair x e) (num b) 10)
    (payload : ∀ e : T, Within logPayload (.pair x e) (rowTree row) 40)
    (keep : Call keptCode x (response (retained b k)) 120)
    (le : width (num b) ≤ width x) (size : width (rowTree row) ≤ width x)
    (small : ∀ a,k=some a → width (Log.recordsTree a) ≤ width x) :
    Appended x b row k := by
  intro W fit ctx I L
  rw [←append_eq]
  have room : space W (retained b k) := by
    cases k with
    | none => exact trivial
    | some r =>
      have := small r rfl
      change width (.pair (num b) (Log.recordsTree r)) ≤ _
      rw [TreeIO.pair_width];omega
  refine write fit ?_ room ?_ ?_ keep ?_ ctx I L
  · change width (.pair (num b) (num row.endpoint.a)) ≤ _
    simp only [TreeIO.pair_width,rowTree,pairCodeTree] at size ⊢
    omega
  · change width (.pair (num b) (rowTree row)) ≤ _
    rw [TreeIO.pair_width];omega
  · apply Call.body
    exact ((press _).yes (((rank _).mk (payload _).left.left).mk (Within.literal (y:=.bit true)))).mono (by decide)
  · apply Call.body
    exact ((press _).yes (((rank _).mk (payload _)).mk (Within.literal (y:=.bit true)))).mono (by decide)

theorem advanced_books (row : PrivateChronological.Row N) (keep : Option Records) (next : Counts) :
    Appended (advanced (model N ctx I cap h b c) row next keep) b row keep := by
  let x := advanced (model N ctx I cap h b c) row next keep
  have arg (e : T) : Within .arg (.pair x e) x 2 := .arg
  apply reached (d:=.nil) (v:=.nil)
  · intro e; exact (arg e).left.right.right.right
  · intro e; exact ((arg e).right.right.left.right.right.right.right.left).mono (by decide)
  · intro e
    have a := arg e
    exact (a.left.right.right.right.right.no a.right.left.left).mono (by decide)
  · apply Call.body
    let e := T.pair keptCode.left .nil
    have a := arg e
    cases keep with
    | none =>
      exact (a.left.right.right.right.right.no (a.left.right.right.right.yes
        (a.right.left.right.right.no (Within.literal (y:=.pair .nil .nil))))).mono (by decide)
    | some r =>
      exact (a.left.right.right.right.right.no (a.left.right.right.right.yes
        (a.right.left.right.right.yes ((a.right.right.left.right.right.right.right.left.mk
          a.right.left.right.right.left).mk (Within.literal (y:=.bit true)))))).mono (by decide)
  · simp only [advanced,closed,model,packet,TreeIO.pair_width];omega
  · simp only [advanced,closed,TreeIO.pair_width];omega
  · intro a eq;subst keep
    simp only [advanced,closed,Option.map_some,Option.getD_some,TreeIO.pair_width];omega

theorem interrupted_books (row : PrivateChronological.Row N) :
    Appended (interrupted (model N ctx I cap h b c) row) b row none := by
  let x := interrupted (model N ctx I cap h b c) row
  have arg (e : T) : Within .arg (.pair x e) x 2 := .arg
  apply reached (d:=.nil) (v:=.tag 1)
  · intro e; exact (arg e).left.right.right.right
  · intro e; exact ((arg e).right.right.left.right.right.right.right.left).mono (by decide)
  · intro e
    have a := arg e
    exact (a.left.right.right.right.right.yes (a.left.right.right.right.right.right.no a.right.left)).mono (by decide)
  · apply Call.body
    have a := arg (.pair keptCode.left .nil)
    exact (a.left.right.right.right.right.yes (Within.literal (y:=.pair .nil .nil))).mono (by decide)
  · simp only [interrupted,closed,model,packet,TreeIO.pair_width];omega
  · simp only [interrupted,closed,TreeIO.pair_width];omega
  · nofun

theorem reported_books (row : PrivateChronological.Row N) (d : ℕ) :
    Appended (reported (model N ctx I cap h b c) row d) b row none := by
  let x := reported (model N ctx I cap h b c) row d
  have arg (e : T) : Within .arg (.pair x e) x 2 := .arg
  apply reached (d:=.nil) (v:=.tag 3)
  · intro e; exact (arg e).left.right.right.right
  · intro e; exact ((arg e).right.right.left.right.right.right.right.left).mono (by decide)
  · intro e
    have a := arg e
    exact (a.left.right.right.right.right.yes (a.left.right.right.right.right.right.yes a.right.left.left)).mono (by decide)
  · apply Call.body
    have a := arg (.pair keptCode.left .nil)
    exact (a.left.right.right.right.right.yes (Within.literal (y:=.pair .nil .nil))).mono (by decide)
  · simp only [reported,closed,model,packet,TreeIO.pair_width];omega
  · simp only [reported,closed,TreeIO.pair_width];omega
  · nofun
end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.advanced_books
#print axioms BitTape.Private.Capture.Slot.reported_books
