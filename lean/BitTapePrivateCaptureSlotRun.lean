module

public import BitTapePrivateCaptureSlot
public import BitTapePrivateCaptureRate
public import BitTapePrivateCaptureSlotPrice

@[expose] public section

/-! Run each of the three fair stages once. The downstream result
determines whether an earlier stage can stop and retain its suffix. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call)
open MainPrivateScreenScan (Counts Caps ScanResult printedOrder)
open MainPrivateScreenReports (State initial)
open PrivateCanonicalProduct (PairCode)
open KalaiClassLaw (Reduced)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open TreeIO (state width)
open BitYPrivate (traceCost)
set_option maxHeartbeats 4500000
set_option maxRecDepth 28000

def classPreparePrice (cap : Caps) := 38*cap.rows.size+100
def bootBand (ctx : T) := ctx.left.right.left

theorem depleted_exec {k N : ℕ} (ctx : T) (key : bootBand ctx=num k)
    (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts) (why : cap.rows≤c.rows ∨ h=0) :
    let x := model N ctx I cap h b c
    let y := if cap.rows≤c.rows then depletedRows x else exhausted x
    classify.Exec (state x true) (state y true) []
      (Suspend.overhead classPrepare classCommit x .nil .nil y false true (classPreparePrice cap) (38*cap.rows.size+120)) := by
  dsimp only
  have get := class_prepare k N ctx I cap h b c key
  have set := class_done (N:=N) ctx I cap h b c
  by_cases full : cap.rows≤c.rows
  · rw [openSlots,ite_eq_left full] at get
    simp only [ite_eq_left full] at set ⊢
    exact Suspend.idle ClassCall.block get set
  · have empty := why.resolve_left full
    rw [openSlots,ite_eq_right full,ite_eq_left empty] at get
    simp only [ite_eq_right full] at set ⊢
    exact Suspend.idle ClassCall.block get set

theorem class_exec {k N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : bootBand ctx=num k)
    (I J : Reduced N) (cap : Caps) (h b : ℕ) (c : Counts) (openRows : c.rows<cap.rows)
    {bits t : List Bool} (margin : BitXUncut.margin N≤t.length)
    (hit : DrawCode.cursor rh grh k N bits=(some J,t)) :
    let x := model N ctx (.ofAccepted I) cap (h+1) b c
    let y := picked x (Endpoint.result I J)
    let q := T.pair (num k) (num N)
    let r := Class.returned (some J)
    ∃ u, bits=u++t ∧ classify.Exec (state x true) (state y true) u
      (Suspend.roundFee classPrepare classCommit x q r y true true (classPreparePrice cap)
        (BitYSlotControl.operationFee N+200) (ClassCall.price k N)) := by
  dsimp only
  have get := class_prepare k N ctx (.ofAccepted I) cap (h+1) b c key
  rw [openSlots,ite_eq_right (Nat.not_le.mpr openRows),ite_eq_right (Nat.succ_ne_zero h)] at get
  have set := class_commit installed ctx I J cap (h+1) b c
  obtain ⟨u,eq,go⟩ := ClassCall.run rh grh odd margin hit
  exact ⟨u,eq,Suspend.go get go set⟩

end BitTape.Private.Capture.Slot


namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call)
open MainPrivateScreenScan (Counts Caps ScanResult printedOrder)
open MainPrivateScreenReports (State initial)
open PrivateCanonicalProduct (PairCode)
open TreeIO (state width)
open BitYPrivate (traceCost)

theorem screen_run {k N W d : ℕ} {G : Draw.Block Pair.Port}
    (pay : ScreenReport.PrivateSpec G d) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (ctx : T) (key : bootBand ctx=num k) (I : PairCode) (cap : Caps) (h b : ℕ) (c : Counts)
    (ok : BitYPrivate.joinedInvariant cap c) (rows : c.rows≤cap.rows)
    (wv : ∀ i,(cap.visits i).size≤W) (wl : cap.launches.size≤W) (wr : cap.rows.size≤W)
    (row : PrivateChronological.Row N) (positive : 0<row.endpoint.a) (fit : row.endpoint.a≤N)
    {bits t : List Bool} {o : ScanResult N row.endpoint.a}
    (got : (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c
      (initial row.endpoint.a positive) bits).result=some (o,t)) :
    let old := model N ctx I cap h b c
    let s := accept old row
    let q := Screens.live k N row.endpoint.a cap c (initial row.endpoint.a positive) printedOrder
    let r := Screens.closed o
    let y := screened old row o
    ∃ u, bits=u++t ∧ (screen G).Exec (state s true) (state y true) u
      (Suspend.roundFee screenPrepare screenCommit s q r y true true 170 90
        (Screens.price k N W+traceCost (ScreenReport.privateCost d k N)
          (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c
            (initial row.endpoint.a positive) bits))) := by
  dsimp only
  let s := model N ctx I cap h b c
  have get := screen_start ctx key I cap h b c row positive
  obtain ⟨u,eq,run⟩ := Screens.exec G rh grh pay pos fit wv wl wr c ok rows (initial row.endpoint.a positive) got
  exact ⟨u,eq,Suspend.go get run (screen_commit s row o)⟩

end BitTape.Private.Capture.Slot


namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call)
open MainPrivateScreenScan (Counts)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open TreeIO (state width)

def factorFee (N Q r a M C J : ℕ) := C+FactorScan.testPrice N Q r a M+15*J+350

theorem factor_commit {N Q r raw : ℕ} {config ctx old cap : T} {C J W : ℕ}
    (val : old.right=ctx) (n : old.left.left=num N)
    (params : Call config ctx (.pair (num raw) (.pair cap (.pair (num Q) (num r)))) C)
    (row : PrivateChronological.Row N) (c : Counts) (fs : SmallPart.Factors) (o : Outcome N Records)
    (pos : 0<N) (labels : ∀ rs,o=.row rs → rs.map Prod.fst=fs)
    (fit : width (FactorScan.tree o)≤W) (wide : c.rows.size≤J) :
    Call (factorCommit config) (.pair (FactorScan.tree o) (launched old row c fs))
      (.pair (verified old row (BitPrivateRowVerify.verify N Q r row.endpoint.a fs c o)) (.bit true))
      (factorFee N Q r row.endpoint.a W C J) := by
  cases o with
  | failed =>
    exact (factor_failed config old row c fs).mono (by unfold factorFee;omega)
  | factor d hd =>
    exact (factor_reported config old row c fs d hd).mono (by unfold factorFee;omega)
  | row rs =>
    have h : width (Log.recordsTree rs)≤W := (Source.width_right (FactorScan.tree (.row rs : Outcome N Records))).trans fit
    exact factor_checked val n params row c fs rs pos (labels rs rfl) h wide

theorem factor_run {N Q r raw : ℕ} {P : Draw.Block Pair.Port} {config ctx old cap : T} {C J W : ℕ}
    (val : old.right=ctx) (n : old.left.left=num N)
    (params : Call config ctx (.pair (num raw) (.pair cap (.pair (num Q) (num r)))) C)
    (row : PrivateChronological.Row N) (c : Counts) (fs : SmallPart.Factors) (o : Outcome N Records)
    (pos : 0<N) (wide : c.rows.size≤J) (src : BitDirectPrivateSlots.Trial N)
    (serve : Entry.Served P ctx N W src) (legal : ∀ pe∈fs,pe.1.Prime ∧ 0<pe.2)
    (prod : SmallPart.value fs≤N) {bits t : List Bool} (hit : BitDirectPrivateSlots.primes src fs bits=some (o,t)) :
    let x := launched old row c fs
    let y := verified old row (BitPrivateRowVerify.verify N Q r row.endpoint.a fs c o)
    ∃ u, bits=u++t ∧ width (FactorScan.tree o)≤FactorScan.bound N W ∧
      (descend config P).Exec (state x true) (state y true) u
        (Suspend.roundFee factorPrepare (factorCommit config) x (FactorScan.input ctx fs) (FactorScan.tree o) y
          true true 100 (factorFee N Q r row.endpoint.a (FactorScan.bound N W) C J)
          (FactorScan.price N W (width ctx) fs.length)) := by
  dsimp only
  obtain ⟨u,eq,fit,go⟩ := FactorScan.exec serve legal prod hit
  have labels (rs : Records) (e : o=.row rs) : rs.map Prod.fst=fs :=
    (BitYSparse.primes_origin src fs bits t rs (e ▸ hit)).1
  have c := factor_commit val n params row c fs o pos labels fit wide
  exact ⟨u,eq,fit,Suspend.go (factor_start old ctx val row _ fs) go c⟩

end BitTape.Private.Capture.Slot
