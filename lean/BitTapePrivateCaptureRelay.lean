module

public import BitTapePrivateCaptureSlotBudget

@[expose] public section

/-! Funded continuation after a successful class draw. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call)
open TreeIO (state width)
open MainPrivateScreenScan (Counts Caps ScanResult printedOrder)
open MainPrivateScreenReports (initial)
open MainPrivateStoppedDriver (SlotReply)
open PrivateWordProduct (Records)
open KalaiClassLaw (Reduced)
open BitYPrivate (traceCost joinedInvariant gateFee)
open BitPrivateInitializedSlot (raw)
set_option maxHeartbeats 660000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 120000

def relayFare (cfg : T) (k N W V C : ℕ) :=
  localFare screenPrepare screenCommit (localRoom k N W V C)+Screens.price k N W+
    localFare factorPrepare (factorCommit cfg) (localRoom k N W V C)+factorBase N V W+1

theorem relay {k N W V C Q r d : ℕ} {ctx cfg : T} {cap : Caps} {G P : Draw.Block Pair.Port}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (key : bootBand ctx=num k) (pos : 0<N) (g : Geometry k N ctx cap W)
    (params : Call cfg ctx (.pair (num (raw k N)) (.pair (config cap) (.pair (num Q) (num r)))) C)
    (qsize : Q.size≤C) (rsize : r.size≤C) (pay : ScreenReport.PrivateSpec G d)
    (src : BitDirectPrivateSlots.Trial N) (serve : Entry.Served P ctx N V src)
    (I : Reduced N) (h b : ℕ) (c : Counts) (fuel : h+b≤raw k N)
    (ok : joinedInvariant cap c) (free : c.rows<cap.rows)
    (row : PrivateChronological.Row N) (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J)
    (positive : 0<row.endpoint.a) (fit : row.endpoint.a≤N)
    {bits rest t : List Bool} {o : ScanResult N row.endpoint.a} {reply : SlotReply N Records}
    (got : (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c
      (initial row.endpoint.a positive) bits).result=some (o,rest))
    (after : After Q r src o rest reply t) :
    let old := model N ctx (.ofAccepted I) cap h b c
    let out := verified old row reply
    let z := BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c
      (initial row.endpoint.a positive) bits
    reply≠.halted .rows ∧ width out≤ span k N W V ∧
    ∃ coins, bits=coins++t ∧ ((screen G).seq (descend cfg P)).Exec (state (accept old row) true) (state out true) coins
      (relayFare cfg k N W V C+(traceCost (gateFee d k N) z+(BitReachedDescentCharge.launched o).toNat*launchFee N)) := by

  dsimp only
  let old := model N ctx (.ofAccepted I) cap h b c
  let M := localRoom k N W V C
  let S := span k N W V
  let debit := traceCost (gateFee d k N) (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N)
    printedOrder c (initial row.endpoint.a positive) bits)
  have oldSmall : width old≤W := g.model I h b c fuel ok free.le
  have funded := receipt_funded cap (ReachedNativeFiveScreens.gate rh grh k N) pos printedOrder c ok
    (initial row.endpoint.a positive) bits rest o got
  have s1 := accepted_width (V:=V) g oldSmall endpt
  have s2 := (g.screens.live fit c ok free.le (initial row.endpoint.a positive) printedOrder (by decide)).trans
    (screen_room k N W V)
  have s3 := screen_output_width (V:=V) g fit free funded
  have s4 := screened_width (V:=V) g oldSmall endpt fit free funded
  dsimp only [old] at s1 s4
  have ss : 4*S+260≤M := by unfold M localRoom S;omega
  have ms : 2*S+87≤M := by omega
  obtain ⟨u,eq,screenedRun⟩ := paid_screen (M:=M) pay rh grh pos ctx key (.ofAccepted I) cap h b c ok free.le
    g.visits g.launches g.rows row positive fit got (by omega)
  have screenedRun' : (screen G).Exec (state (accept old row) true) (state (screened old row o) true) u
      (localFare screenPrepare screenCommit M+Screens.price k N W+debit) := screenedRun
  clear screenedRun
  cases o with
  | discarded e =>
    obtain ⟨rfl,rfl⟩ := after
    have idle := factor_hold (P:=P) cfg (j:=4) (W:=M) (by decide)
      (x:=old) (payload:=(advanced old row e none).right.left) (by exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 s4) 87).trans ms)
    refine ⟨by simp, s4,u,eq,?_⟩
    have fin := screenedRun'.seq idle
    rw [List.append_nil] at fin
    exact fin.mono (by simp only [BitReachedDescentCharge.launched, Bool.toNat_false, Nat.zero_mul]; change _≤relayFare cfg k N W V C+(debit+0);unfold relayFare;dsimp only [M];omega)
  | stopped why =>
    obtain ⟨rfl,rfl⟩ := after
    have idle := factor_hold (P:=P) cfg (j:=5) (W:=M) (by decide)
      (x:=old) (payload:=(interrupted old row).right.left) (by exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 s4) 87).trans ms)
    refine ⟨by simp,s4,u,eq,?_⟩
    have fin := screenedRun'.seq idle
    rw [List.append_nil] at fin
    exact fin.mono (by simp only [BitReachedDescentCharge.launched, Bool.toNat_false, Nat.zero_mul]; change _≤relayFare cfg k N W V C+(debit+0);unfold relayFare;dsimp only [M];omega)
  | launch e st ready =>
    obtain ⟨ret,hit,rfl⟩ := after
    have prot : joinedInvariant cap e ∧ e.rows=c.rows := funded
    have prod := ready.1.trans_le fit
    obtain ⟨_,_,resultSmall,_⟩ := FactorScan.exec serve st.valid prod hit
    have sx := factor_input_width (V:=V) g st.valid prod
    have sy := resultSmall.trans (source_room k N W V)
    have sz := verified_width (Q:=Q) (r:=r) (fs:=st.factors) g oldSmall endpt free prot resultSmall
    have fare := factor_fee_le (V:=V) (W:=W) qsize rsize fit
    have wide : e.rows.size≤W := (Nat.size_le_size (prot.2.trans_le free.le)).trans g.rows
    have feeRoom : 4*S+100+verifyRoom N V W C≤M := by unfold M localRoom S;omega
    let reply := BitPrivateRowVerify.verify N Q r row.endpoint.a st.factors e ret
    have inputWidth : width (launched old row e st.factors)≤S := s4
    have outputWidth : width (verified old row reply)≤S := sz
    have fitLocal : width (launched old row e st.factors)+width (FactorScan.input ctx st.factors)+
        width (FactorScan.tree ret)+width (verified old row reply)+
        100+factorFee N Q r row.endpoint.a (FactorScan.bound N V) C W≤M := by omega
    obtain ⟨v,last,done⟩ := paid_factor (M:=M) (J:=W) (old:=old) (W:=W) rfl rfl g.context params
      row e st.factors ret pos wide src serve st.valid prod hit fitLocal
    have screenedPhase : (screen G).Exec (state (accept old row) true)
        (state (launched old row e st.factors) true) u
        (localFare screenPrepare screenCommit M+Screens.price k N W+debit) := screenedRun'
    have joined := screenedPhase.seq done
    have neq : reply≠.halted .rows := verify_ne_rows ret
    refine ⟨neq,outputWidth,u++v,by rw [eq,last,List.append_assoc],?_⟩
    simp only [BitReachedDescentCharge.launched,Bool.toNat_true,Nat.one_mul]
    refine joined.mono ?_
    unfold relayFare
    dsimp only [M, debit]
    omega
end BitTape.Private.Capture.Slot
