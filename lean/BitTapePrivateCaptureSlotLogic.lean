module

public import BitTapePrivateCaptureSlotRun

@[expose] public section

/-! Three sequential transactions implement one slot. A bypass consumes
no bits and retains the serialized result. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open TreeIO (state width)
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
set_option maxRecDepth 26000
set_option maxHeartbeats 3300000

def bills (config : T) (W A B : ℕ) : ℕ :=
  localFare classPrepare classCommit W+A+
  (localFare screenPrepare screenCommit W+B+
    (localFare factorPrepare (factorCommit config) W+8))

theorem screen_hold {G : Draw.Block Pair.Port} {x payload : T} {j W : ℕ}
    (tag : j≤2) (fit : 2*width (closed x (.tag j) payload)+37≤W) :
    (screen G).Exec (state (closed x (.tag j) payload) true)
      (state (closed x (.tag j) payload) true) [] (localFare screenPrepare screenCommit W) := by
  exact idle_paid (Screens.block G) (screen_skip x payload tag) (screen_unchanged _) (by omega)

theorem factor_hold {P : Draw.Block Pair.Port} (config : T) {x payload : T} {j W : ℕ}
    (tag : j≤5) (fit : 2*width (closed x (.tag j) payload)+87≤W) :
    (descend config P).Exec (state (closed x (.tag j) payload) true)
      (state (closed x (.tag j) payload) true) [] (localFare factorPrepare (factorCommit config) W) := by
  exact idle_paid (FactorScan.block P) (factor_skip x payload tag) (factor_unchanged config _) (by omega)

theorem closed_paid {G P : Draw.Block Pair.Port} {x y : T} (config : T) {u : List Bool} {n W A B : ℕ}
    (head : classify.Exec (state x true) (state y true) u (localFare classPrepare classCommit W+A))
    (mid : (screen G).Exec (state y true) (state y true) [] (localFare screenPrepare screenCommit W))
    (last : (descend config P).Exec (state y true) (state y true) [] (localFare factorPrepare (factorCommit config) W)) :
    (logic config G P).Exec (state x true) (state y true) u (bills config W A B+n) := by
  have run := head.seq (mid.seq last)
  simp only [List.append_nil] at run
  exact run.mono (by unfold bills;omega)

theorem join_paid {G P : Draw.Block Pair.Port} {config x y z out : T} {u v t : List Bool}
    {W A B charge1 charge2 : ℕ}
    (head : classify.Exec (state x true) (state y true) u (localFare classPrepare classCommit W+A))
    (mid : (screen G).Exec (state y true) (state z true) v (localFare screenPrepare screenCommit W+B+charge1))
    (last : (descend config P).Exec (state z true) (state out true) t (localFare factorPrepare (factorCommit config) W+charge2)) :
    (logic config G P).Exec (state x true) (state out true) (u++(v++t)) (bills config W A B+(charge1+charge2)) := by
  exact (head.seq (mid.seq last)).mono (by unfold bills;omega)

theorem paid_idle {k N W A : ℕ} (ctx : T) (key : bootBand ctx=num k)
    (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) (why : cap.rows≤c.rows ∨ h=0)
    (fit : let x := model N ctx I cap h b c
      let y := if cap.rows≤c.rows then depletedRows x else exhausted x
      width x+2+width y+classPreparePrice cap+(38*cap.rows.size+120)≤W) :
    let x := model N ctx I cap h b c
    let y := if cap.rows≤c.rows then depletedRows x else exhausted x
    classify.Exec (state x true) (state y true) [] (localFare classPrepare classCommit W+A) := by
  dsimp only at fit ⊢
  have ex := depleted_exec (N:=N) ctx key I cap h b c why
  exact ex.mono (by
    have paid := local_paid classPrepare classCommit (model N ctx I cap h b c) .nil .nil
      (if cap.rows≤c.rows then depletedRows (model N ctx I cap h b c) else exhausted (model N ctx I cap h b c))
      false true (classPreparePrice cap) (38*cap.rows.size+120) W (by simpa only [TreeIO.nil_width] using fit)
    omega)

theorem paid_class {k N W : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : bootBand ctx=num k)
    (I J : Reduced N) (cap : Caps) (h b : ℕ) (c : Counts) (openRows : c.rows<cap.rows)
    {bits t : List Bool} (margin : BitXUncut.margin N≤t.length)
    (hit : DrawCode.cursor rh grh k N bits=(some J,t))
    (fit : let x := model N ctx (.ofAccepted I) cap (h+1) b c
      let y := picked x (Endpoint.result I J)
      width x+width (.pair (num k) (num N))+width (Class.returned (some J))+width y+
        classPreparePrice cap+(BitYSlotControl.operationFee N+200)≤W) :
    let x := model N ctx (.ofAccepted I) cap (h+1) b c
    let y := picked x (Endpoint.result I J)
    ∃ u, bits=u++t ∧ classify.Exec (state x true) (state y true) u
      (localFare classPrepare classCommit W+ClassCall.price k N) := by
  dsimp only at fit ⊢
  obtain ⟨u,eq,r⟩ := class_exec rh grh odd installed ctx key I J cap h b c openRows margin hit
  have paid := local_paid classPrepare classCommit (model N ctx (.ofAccepted I) cap (h+1) b c)
    (.pair (num k) (num N)) (Class.returned (some J)) (picked (model N ctx (.ofAccepted I) cap (h+1) b c) (Endpoint.result I J))
    true true (classPreparePrice cap) (BitYSlotControl.operationFee N+200) W fit
  exact ⟨u,eq,r.mono (by unfold Suspend.roundFee; unfold Suspend.overhead at paid; omega)⟩

end BitTape.Private.Capture.Slot

namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open TreeIO (state width)
open BitYCost (Call)
open MainPrivateScreenScan (Caps Counts ScanResult printedOrder)
open MainPrivateScreenReports (initial)
open MainInternalChildLoop (Outcome)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open BitYPrivate (traceCost)
set_option maxRecDepth 28000
set_option maxHeartbeats 4300000

theorem paid_screen {k N W d M : ℕ} {G : Draw.Block Pair.Port}
    (pay : ScreenReport.PrivateSpec G d) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (ctx : T) (key : bootBand ctx=num k) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts)
    (ok : BitYPrivate.joinedInvariant cap c) (rows : c.rows≤cap.rows)
    (wv : ∀ j,(cap.visits j).size≤W) (wl : cap.launches.size≤W) (wr : cap.rows.size≤W)
    (row : PrivateChronological.Row N) (positive : 0<row.endpoint.a) (fit : row.endpoint.a≤N)
    {bits t : List Bool} {o : ScanResult N row.endpoint.a}
    (got : (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c
      (initial row.endpoint.a positive) bits).result=some (o,t))
    (space : let old := model N ctx I cap h b c
      width (accept old row)+width (Screens.live k N row.endpoint.a cap c (initial row.endpoint.a positive) printedOrder)+
      width (Screens.closed o)+width (screened old row o)+170+90≤M) :
    let old := model N ctx I cap h b c
    ∃ u, bits=u++t ∧ (screen G).Exec (state (accept old row) true) (state (screened old row o) true) u
      (localFare screenPrepare screenCommit M+Screens.price k N W+
        traceCost (ScreenReport.privateCost d k N)
          (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c
            (initial row.endpoint.a positive) bits)) := by
  dsimp only at space ⊢
  let old := model N ctx I cap h b c
  obtain ⟨u,eq,run⟩ := screen_run pay rh grh pos ctx key I cap h b c ok rows wv wl wr row positive fit got
  have overhead := local_paid screenPrepare screenCommit (accept old row)
    (Screens.live k N row.endpoint.a cap c (initial row.endpoint.a positive) printedOrder)
    (Screens.closed o) (screened old row o) true true 170 90 M space
  exact ⟨u,eq,run.mono (by unfold Suspend.roundFee; unfold Suspend.overhead at overhead; dsimp only [old] at overhead; omega)⟩

def factorBase (N V W : ℕ) := (N.size+V+W+2)^FactorScan.exponent

theorem paid_factor {N Q r raw : ℕ} {P : Draw.Block Pair.Port} {config ctx old cap : T} {C J V W M : ℕ}
    (val : old.right=ctx) (n : old.left.left=num N) (smallCtx : width ctx≤W)
    (params : Call config ctx (.pair (num raw) (.pair cap (.pair (num Q) (num r)))) C)
    (row : PrivateChronological.Row N) (c : Counts) (fs : SmallPart.Factors) (o : Outcome N Records)
    (pos : 0<N) (wide : c.rows.size≤J) (src : BitDirectPrivateSlots.Trial N)
    (serve : Entry.Served P ctx N V src) (legal : ∀ pe∈fs,pe.1.Prime ∧ 0<pe.2)
    (prod : SmallPart.value fs≤N) {bits t : List Bool} (hit : BitDirectPrivateSlots.primes src fs bits=some (o,t))
    (space : width (launched old row c fs)+width (FactorScan.input ctx fs)+width (FactorScan.tree o)+
      width (verified old row (BitPrivateRowVerify.verify N Q r row.endpoint.a fs c o))+
      100+factorFee N Q r row.endpoint.a (FactorScan.bound N V) C J≤M) :
    ∃ u, bits=u++t ∧ (descend config P).Exec (state (launched old row c fs) true)
      (state (verified old row (BitPrivateRowVerify.verify N Q r row.endpoint.a fs c o)) true) u
      (localFare factorPrepare (factorCommit config) M+factorBase N V W+launchFee N) := by
  obtain ⟨u,eq,_,run⟩ := factor_run val n params row c fs o pos wide src serve legal prod hit
  have paid := local_paid factorPrepare (factorCommit config) (launched old row c fs)
    (FactorScan.input ctx fs) (FactorScan.tree o)
    (verified old row (BitPrivateRowVerify.verify N Q r row.endpoint.a fs c o))
    true true 100 (factorFee N Q r row.endpoint.a (FactorScan.bound N V) C J) M space
  have fits := FactorScan.first legal prod V
  have h : fs.length≤N.size := by simpa only [List.length_nil,Nat.add_zero] using fits.size
  have k := Nat.mul_le_mul_right (BitReachedDescentCharge.perLaunchBudget N) h
  have z := Nat.pow_le_pow_left (show N.size+V+width ctx+2≤N.size+V+W+2 by omega) FactorScan.exponent
  exact ⟨u,eq,run.mono (by unfold Suspend.roundFee FactorScan.price factorBase launchFee; unfold Suspend.overhead at paid; omega)⟩

end BitTape.Private.Capture.Slot
