module

public import BitTapePrivateCaptureSlotBounds
public import BitTapePrivateCaptureSlot

@[expose] public section

/-! Transport the local width bounds through the exact endpoint,
screen and verification matches, on funded slots. -/
namespace BitTape.Private.Capture.Slot
open BitXCode (T)
open MainPrivateScreenScan (Caps Counts ScanResult bumpRow)
open PrivateWordProduct (Records)
open KalaiClassLaw (Reduced)
open TreeIO (width)
open BitYPrivate (joinedInvariant)
open MainInternalChildLoop (Outcome)
open BitPrivateRowVerify (verify)
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 24000

variable {k N W V : ℕ} {ctx x : T} {cap : Caps}
  {row : PrivateChronological.Row N} {n : ℕ} {d : Counts}

theorem picked_width (g : Geometry k N ctx cap W) (old : width x≤W)
    (pos : 0<N) (I J : Reduced N) :
    width (picked x (Endpoint.result I J)) ≤ span k N W V := by
  cases e : Endpoint.result I J with
  | factor t => exact discovered_width k V old (divisor_le pos e)
  | accepted r => exact accepted_width g old (Endpoint.endpoint I J pos e)

theorem screen_output_width {o : ScanResult N row.endpoint.a} (g : Geometry k N ctx cap W)
    (fit : row.endpoint.a ≤ N) (free : n < cap.rows) (paid : funded cap n o) :
    width (Screens.closed o) ≤ span k N W V := by
  apply le_trans _ (screen_room k N W V)
  apply g.screens.exit o fit
  cases o with
  | stopped => trivial
  | discarded c | launch c =>
    exact ⟨paid.1,paid.2.trans_le free.le⟩

theorem screened_width {o : ScanResult N row.endpoint.a} (g : Geometry k N ctx cap W)
    (old : width x≤W) (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J)
    (fit : row.endpoint.a ≤ N) (free : n < cap.rows) (paid : funded cap n o) :
    width (screened x row o) ≤ span k N W V := by
  cases o with
  | stopped => exact interrupted_width g old endpt
  | discarded c =>
    have size := g.counts c paid.1 (paid.2.trans_le free.le)
    exact advanced_width (keep:=none) g old endpt size (by simp)
  | launch c s ready =>
    have size := g.counts c paid.1 (paid.2.trans_le free.le)
    exact launched_width g old endpt size s.valid (ready.1.trans_le fit)

theorem verified_width {Q r : ℕ} {fs : SmallPart.Factors} {o : Outcome N Records}
    (g : Geometry k N ctx cap W) (old : width x≤W) (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J)
    (free : n < cap.rows) (paid : joinedInvariant cap d ∧ d.rows=n)
    (fit : width (FactorScan.tree o) ≤ FactorScan.bound N V) :
    width (verified x row (verify N Q r row.endpoint.a fs d o)) ≤ span k N W V := by
  have counted := g.counts d paid.1 (paid.2.trans_le free.le)
  have discarded := advanced_width (V:=V) (keep:=none) g old endpt counted (by simp)
  cases o with
  | failed => exact discarded
  | factor t ht => exact reported_width g old endpt ht.2.1.le
  | row rs =>
    rw [verify]
    split
    · have paid' := g.counts (bumpRow d) paid.1 (show d.rows+1 ≤ cap.rows by omega)
      apply advanced_width (keep:=some rs) g old endpt paid'
      intro ys eq
      cases eq
      simp only [FactorScan.tree,TreeIO.pair_width] at fit
      omega
    · exact discarded

theorem divisor_pos {d : ℕ} {I J : Reduced N} (pos : 0<N) (e : Endpoint.result I J=.factor d) :
    0 < d := by
  unfold Endpoint.result PrivateChronological.step PrivateChronological.stepCore at e
  dsimp only at e
  unfold PrivateChronological.guard at e
  dsimp only at e
  split_ifs at e <;> simp only [PrivateChronological.Slot.factor.injEq] at e
  all_goals subst d; exact Nat.gcd_pos_of_pos_right _ pos

theorem verify_ne_rows {Q r a : ℕ} {fs : SmallPart.Factors} (o : Outcome N Records) :
    verify N Q r a fs d o ≠ .halted .rows := by
  cases o with
  | failed | factor => simp [verify]
  | row rs => rw [verify]; split <;> simp

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.picked_width
#print axioms BitTape.Private.Capture.Slot.verified_width
