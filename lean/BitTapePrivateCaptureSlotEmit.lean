module

public import BitTapePrivateCaptureSlotEmitBooks
public import BitTapePrivateCaptureSlotEmitFinish

@[expose] public section

/-! All six reachable completion tags. Each slot writes exactly the
local records and exit marker it owns, without reading prior history. -/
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


def emitExponent := ((book_poly.add (.const 1)).add finish_poly).choose
def emitCost (W : ℕ) := (W+2)^emitExponent

theorem augment_small : Small id (fun W : ℕ=>17*W+34+TreeIO.fee sourcePair (4*W+6)) := by
  have i : Small (@id ℕ) id := Small.scale
  have c := Small.const (w:=@id ℕ)
  exact (((c 17).mul i).add (c 34)).add (Elliptic.fee_small sourcePair
    (((c 4).mul i).add (c 6)))

def augmentExponent := augment_small.choose
def augmentCost (W : ℕ) := (W+2)^augmentExponent
theorem augment_paid (ha : width ctx≤W) (hb : width x≤W) :
    augmentPrice ctx x ≤ augmentCost W := by
  apply le_trans _ (augment_small.choose_spec W)
  have fit : width (.pair x ctx)≤2*W+1 := by rw [TreeIO.pair_width];omega
  have h := ((TreeIO.each sourcePair).choose_spec (.pair x ctx) (.pair x ctx) true 4).trans
    (Nat.pow_le_pow_left (show width (.pair x ctx)+width (.pair x ctx)+4+2≤4*W+6+2 by omega) _)
  change augmentPrice ctx x ≤ 17*W+34+TreeIO.fee sourcePair (4*W+6)
  unfold augmentPrice Query.fee TreeIO.fee
  omega

theorem augment_rate {X : ℕ→Type} {m : BitYBackend.Cost X} (s : BitYBackend.Rate 0 m) :
    BitYBackend.Rate 0 (fun N a=>augmentCost (m N a)) := (s.add (.c 2)).pow _

theorem emit_rate {X : ℕ→Type} {m : BitYBackend.Cost X} (s : BitYBackend.Rate 0 m) :
    BitYBackend.Rate 0 (fun N a=>emitCost (m N a)) := (s.add (.c 2)).pow _

theorem pair_exec {J : Books} {s on : Bool} {y : T} {d : ℕ}
    (write : books.Exec (before ctx I x L) (before ctx I x J) (bookFee W))
    (finish : Slot.finish.Exec (before ctx I x J) (done ctx I J d s y on) (finishCost W)) :
    emitRun.Exec (before ctx I x L) (done ctx I J d s y on) [] (emitCost W) :=
  (write.draw.seq finish.draw).mono (((book_poly.add (.const 1)).add finish_poly).choose_spec W)

theorem emit_exhausted (ctx : T) (I : PairCode) (L : Books)
    (fit : width (exhausted x)≤W) :
    emitRun.Exec (before ctx I (exhausted x) L)
      (Capture.closed ctx I [] [] L) [] (emitCost W) :=
  pair_exec (unwritten (n:=0) (by decide) x .nil fit ctx I L)
    (finish_exec fit (none_outcome x) (by simp) (by nofun) (early_update (j:=0) x .nil (by decide))
      (by rw [TreeIO.nil_width];omega) (by intros;rfl))

theorem emit_depleted (ctx : T) (I : PairCode) (L : Books)
    (fit : width (depletedRows x)≤W) :
    emitRun.Exec (before ctx I (depletedRows x) L)
      (Capture.closed ctx I [] [.bit true] L) [] (emitCost W) :=
  pair_exec (unwritten (n:=1) (by decide) x .nil fit ctx I L)
    (finish_exec fit (rows_outcome x) (by simp) (by intros;rfl) (early_update (j:=1) x .nil (by decide))
      (by rw [TreeIO.nil_width];omega) (by intros;rfl))

theorem emit_discovered {d : ℕ} (ctx : T) (I : PairCode) (L : Books)
    (fit : width (discovered x d)≤W) (pos : 0<d) :
    emitRun.Exec (before ctx I (discovered x d) L)
      (Capture.closed ctx I (bin d) [.bit false] L) [] (emitCost W) := by
  have small : d.size ≤ W := by
    have := Source.num_lower d
    simp only [discovered,closed,TreeIO.pair_width] at fit
    omega
  have job := pair_exec (unwritten (n:=2) (by decide) x (num d) fit ctx I L)
    (finish_exec fit (direct_outcome x d) small (by nofun)
      (early_update (j:=2) x (num d) (by decide)) (by rw [TreeIO.nil_width];omega) (by intros;rfl))
  simpa only [discovered,done,Bool.false_eq_true,ite_false,status,ite_eq_right pos.ne'] using job

variable {row : PrivateChronological.Row N}

theorem emit_advanced {keep : Option Records} {next : Counts} (L : Books)
    (fit : width (advanced (model N ctx I cap (h+1) b c) row next keep) ≤ W) :
    emitRun.Exec (before ctx I (advanced (model N ctx I cap (h+1) b c) row next keep) L)
      (live N ctx I cap h (b+1) next (L.add (bump b row keep))) [] (emitCost W) := by
  have w := advanced_books (ctx:=ctx) (I:=I) (cap:=cap) (h:=h+1) (b:=b) (c:=c) row keep next W fit ctx I L
  obtain ⟨active,sz⟩ := next_update row keep next fit
  exact pair_exec w (finish_exec fit (ordinary_outcome (j:=4) _ _ (by decide) (by decide))
    (by simp) (by nofun) active sz (by nofun))

theorem emit_interrupted (L : Books)
    (fit : width (interrupted (model N ctx I cap h b c) row) ≤ W) :
    emitRun.Exec (before ctx I (interrupted (model N ctx I cap h b c) row) L)
      (Capture.closed ctx I [] [] (L.add (bump b row none))) [] (emitCost W) := by
  have w := interrupted_books (ctx:=ctx) (I:=I) (cap:=cap) (h:=h) (b:=b) (c:=c) row W fit ctx I L
  exact pair_exec w (finish_exec fit (ordinary_outcome (j:=5) _ _ (by decide) (by decide))
    (by simp) (by nofun) (final_update (j:=5) _ _ (by decide) (by decide))
    (by rw [TreeIO.nil_width];omega) (by intros;rfl))

theorem emit_reported {d : ℕ} (L : Books)
    (fit : width (reported (model N ctx I cap h b c) row d) ≤ W) (pos : 0<d) :
    emitRun.Exec (before ctx I (reported (model N ctx I cap h b c) row d) L)
      (Capture.closed ctx I (bin d) [.bit false] (L.add (bump b row none))) [] (emitCost W) := by
  have w := reported_books (ctx:=ctx) (I:=I) (cap:=cap) (h:=h) (b:=b) (c:=c) row d W fit ctx I L
  have small : d.size ≤ W := by
    have := Source.num_lower d
    simp only [reported,closed,TreeIO.pair_width] at fit
    omega
  have job := pair_exec w (finish_exec fit (later_outcome _ row d) small (by nofun)
    (final_update (j:=7) _ _ (by decide) (by decide)) (by rw [TreeIO.nil_width];omega) (by intros;rfl))
  simpa only [done,Bool.false_eq_true,ite_false,status,ite_eq_right pos.ne'] using job

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.emit_advanced
#print axioms BitTape.Private.Capture.Slot.emit_discovered
#print axioms BitTape.Private.Capture.Slot.emit_reported
