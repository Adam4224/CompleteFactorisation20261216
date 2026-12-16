module

public import BitTapePrivateScreens
public import BitYPrivateVisitReserve
public import BitTapePrivateSourceChildBudget

@[expose] public section

/-! Each successful report extends the exact visit receipt by its
printed band. The loop closes on the same suffix as the screen reader. -/
noncomputable section
namespace BitTape.Private.Screens
open BitXCode (T num)
open MainPrivateScreenScan (Caps Counts ScanResult bumpVisit bumpLaunch)
open MainPrivateScreenReports (State Report)
open TreeIO (width state)
open BitYFeasible (Small)
open BitYPrivate (traceCost)
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 28000

theorem layerSmall : Small Source.Load.size fun s=>
    Suspend.overhead prepareCode commitCode s.x s.a s.b s.y s.start s.stop s.u s.v+2 := by
  have H := Small.scale (w:=Source.Load.size)
  exact (Suspend.overhead_small prepareCode commitCode
    (H.mono (by intro s; unfold Source.Load.size; omega))
    (H.mono (by intro s; unfold Source.Load.size; omega))
    (H.mono (by intro s; unfold Source.Load.size; omega))
    (H.mono (by intro s; unfold Source.Load.size; omega))
    (H.mono (by intro s; unfold Source.Load.size; omega))
    (H.mono (by intro s; unfold Source.Load.size; omega))).add (.const 2)

def fee (W : ℕ) := (W+2)^Classical.choose layerSmall

theorem layer_pay (x y p q : T) (a b : Bool) (n m W : ℕ)
    (fit : width x+width p+width q+width y+n+m≤W) :
    Suspend.overhead prepareCode commitCode x p q y a b n m+2≤fee W :=
  (Classical.choose_spec layerSmall ⟨x,p,q,y,a,b,n,m⟩).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right fit 2) _)

theorem trace_nil {R : Type} (p : Fin 5→ℕ) (r : Option (R×List Bool)) :
    traceCost p ⟨r,[]⟩=0 := by
  simp only [traceCost,BitScreenTraffic.Receipt.uses,BitScreenTraffic.useCount,Nat.zero_mul,Finset.sum_const_zero]

theorem trace_cons {R : Type} (p : Fin 5→ℕ) (a : Fin 5) (m : ℕ)
    (r : BitScreenTraffic.Receipt R) :
    traceCost p ⟨r.result,(a,m)::r.visits⟩=p a+traceCost p r := by
  have h : (∑ i : Fin 5,(if a=i then 1 else 0)*p i)=p a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ ne
      simp only [ite_eq_right (Ne.symm ne),Nat.zero_mul]
    · intro miss
      exact (miss (Finset.mem_univ a)).elim
  simp only [traceCost,BitScreenTraffic.Receipt.uses,BitScreenTraffic.useCount,Nat.add_mul,Finset.sum_add_distrib,h]

theorem trace_single {R : Type} (p : Fin 5→ℕ) (a : Fin 5) (m : ℕ)
    (r : Option (R×List Bool)) : traceCost p ⟨r,[(a,m)]⟩ = p a := by
  simpa only [trace_nil,Nat.add_zero] using (trace_cons p a m ⟨r,[]⟩)

structure LocalWidths (k N : ℕ) (cap : Caps) (W B : ℕ) : Prop where
  band : ∀ i,(cap.visits i).size≤W
  launch : cap.launches.size≤W
  live : ∀ {a}, a≤N → ∀ (c : Counts), BitYPrivate.joinedInvariant cap c → c.rows≤cap.rows → ∀ (s : MainPrivateScreenReports.State a) (js : List (Fin 5)),
    js.length≤5 → width (live k N a cap c s js)≤B
  reports : ∀ {i a} {r : Report N i a}, a≤N → BitYScreen.Nice r → width (ScreenReport.privateOutput r)≤B
  request : ∀ i a, a≤N → width (ScreenReport.privateInput k N i a)≤B
  exit : ∀ {a} (r : ScanResult N a), a≤N →
    (match r with
      | .discarded c | .launch c _ _=>BitYPrivate.joinedInvariant cap c ∧ c.rows≤cap.rows
      | .stopped _=>True) → width (closed r)≤B
  work : prepareFare cap W + reportFare N W + finalFare N W + 90 ≤ B

theorem visit_allowed {cap : Caps} {c : Counts} {j : Fin 5}
    (valid : BitYPrivate.joinedInvariant cap c) (room : c.visits j<cap.visits j) :
    BitYPrivate.joinedInvariant cap (bumpVisit c j) := by
  refine ⟨?_,valid.2⟩
  intro i
  by_cases eq : i=j
  · subst i; simpa only [bumpVisit,Function.update_self] using (show c.visits j+1≤cap.visits j from room)
  · simpa only [bumpVisit,Function.update_of_ne eq] using valid.1 i

theorem finish_valid {N a : ℕ} {cap : Caps} {c : Counts} (pos : 0<N)
    (ok : BitYPrivate.joinedInvariant cap c) (rows : c.rows≤cap.rows) (s : MainPrivateScreenReports.State a) :
    match BitLiteralWindowScan.finish pos cap c s with
    | .discarded c | .launch c _ _=>BitYPrivate.joinedInvariant cap c ∧ c.rows≤cap.rows
    | .stopped _=>True := by
  rw [BitLiteralWindowScan.finish]
  by_cases h : BitPrivateBandTest.ready N s=true
  · rw [dite_eq_left h]
    by_cases free : c.launches<cap.launches
    · rw [ite_eq_left free]
      exact ⟨⟨ok.1,free⟩,rows⟩
    · rw [ite_eq_right free]; trivial
  · rw [dite_eq_right h]; exact ⟨ok,rows⟩

end BitTape.Private.Screens

/-! Realize the funded visit loop on a short work tape. A visit's fair
prefix is charged once, using the same receipt as the source ledger. -/
noncomputable section
namespace BitTape.Private.Screens
open MainPrivateScreenScan (Caps Counts ScanResult bumpVisit)
open MainPrivateScreenReports (State Report)
open TreeIO (state width)
open BitYPrivate (traceCost)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def screenTravel (P : Draw.Block Pair.Port) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {k N a d W B : ℕ} {cap : Caps} (law : ScreenReport.PrivateSpec P d)
    (pos : 0<N) (fit : a≤N) (wfit : LocalWidths k N cap W B) (js : List (Fin 5)) (len : js.length≤5)
    (c : Counts) (ok : BitYPrivate.joinedInvariant cap c) (rows : c.rows≤cap.rows) (s : MainPrivateScreenReports.State a)
    {bits t : List Bool} {o : ScanResult N a}
    (hit : (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) js c s bits).result=some (o,t)) :
    ∃ u, bits=u++t ∧ (lap P).Travel .second (state (live k N a cap c s js) true)
      (state (closed o) false) u
      ((js.length+1)*fee (5*B+10)+traceCost (ScreenReport.privateCost d k N)
        (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) js c s bits)) := by
  let F := fee (5*B+10)
  induction js generalizing c s bits with
  | nil =>
    have hs : ReachedFiveScreenScan.finish cap c s=o := (Prod.mk.inj (Option.some.inj hit)).1
    have tip : bits=t := (Prod.mk.inj (Option.some.inj hit)).2
    subst t
    rw [←BitLiteralWindowScan.finish_eq pos] at hs
    have pr := prepare_nil k N a cap c s
    have run := commit_nil (k:=k) pos fit cap c s W wfit.launch
      ((Nat.size_le_size ok.2).trans wfit.launch)
    have wk := wfit.live fit c ok rows s [] (by simp)
    have wr := wfit.exit (BitLiteralWindowScan.finish pos cap c s) fit (finish_valid pos ok rows s)
    have bill := layer_pay (live k N a cap c s []) (closed (BitLiteralWindowScan.finish pos cap c s))
      .nil .nil false false 20 (finalFare N W+30) (5*B+10) (by simp only [TreeIO.nil_width]; have := wfit.work; omega)
    have paid := ((Suspend.idle (active:=false) P pr run).travel (BitTape.Private.Source.active_ne _)).mono bill
    refine ⟨[],rfl,?_⟩
    rw [←hs]
    simpa only [lap,BitScreenTraffic.receipt,trace_nil,List.length_nil,Nat.zero_add,Nat.one_mul,Nat.add_zero] using paid
  | cons j js ih =>
    have tailLen : js.length≤5 := by simp only [List.length_cons] at len; omega
    by_cases room : c.visits j<cap.visits j
    · have pr := prepare_go k N a cap c s j js room W (wfit.band j)
      have sz := (BitYScreen.limits s).2.2.trans fit
      cases got : (ReachedNativeFiveScreens.gate rh grh k N j s.remaining s.remaining_pos).read bits with
      | none => simp only [BitScreenTraffic.receipt,ite_eq_left room] at hit; rw [got] at hit; contradiction
      | some reply =>
        obtain ⟨r,rest⟩ := reply
        have gateEq := BitPrivatePaidScreen.gate_eq rh grh k N pos j s.remaining s.remaining_pos
        have actual : BitPrivatePaidScreen.gate rh grh k N j s.remaining s.remaining_pos bits=some (r,rest) :=
          (congrFun gateEq bits).trans got
        obtain ⟨v,bitsEq,draw⟩ := law rh grh k N j s.remaining s.remaining_pos sz actual
        let s' := MainPrivateScreenReports.advance s r
        let c' := bumpVisit c j
        have ok' := visit_allowed ok room
        have nice := BitYScreen.gate_shape rh grh s.remaining_pos sz actual
        have wr := wfit.reports sz nice
        have wp := wfit.request j s.remaining sz
        have wx := wfit.live fit c ok rows s (j::js) len
        have call := report_call (k:=k) pos fit cap c s j js r W
          (fun i=>(Nat.size_le_size (ok.1 i)).trans (wfit.band i)) nice
        unfold afterReport at call
        rw [BitLiteralWindowScan.update_eq] at call
        by_cases good : MainPrivateScreenReports.passes N j (MainPrivateScreenReports.advance s r)
        · have check := (BitPrivateBandTest.passes_iff pos j s').mpr good
          rw [ite_eq_left check] at call
          have wy := wfit.live fit c' ok' rows s' js tailLen
          have bill := layer_pay (live k N a cap c s (j::js)) (live k N a cap c' s' js)
            (ScreenReport.privateInput k N j s.remaining) (ScreenReport.privateOutput r) true true
            (prepareFare cap W) (reportFare N W) (5*B+10) (by have := wfit.work; omega)
          have run := (Suspend.go (active:=true) pr draw call).travel (BitTape.Private.Source.active_ne _)
          have step := run.mono (show _≤ScreenReport.privateCost d k N j+F by
            unfold Suspend.overhead Suspend.roundFee F at *;unfold c' s' at bill; omega)
          have h : (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) js c' s' rest).result=some (o,t) := by
            simpa only [BitScreenTraffic.receipt,ite_eq_left room,got,ite_eq_left good,s',c'] using hit
          obtain ⟨z,rs,last⟩ := ih tailLen c' ok' rows s' h
          refine ⟨v++z,by rw [bitsEq,rs,List.append_assoc],(step.trans last).mono ?_⟩
          simp only [BitScreenTraffic.receipt,ite_eq_left room,got,ite_eq_left good,trace_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
          unfold F c' s'
          omega
        · have check : ¬BitPrivateBandTest.passes N j s'=true := fun h=>
            good ((BitPrivateBandTest.passes_iff pos j s').mp h)
          rw [ite_eq_right check] at call
          have end' : some (.discarded c',rest)=some (o,t) := by
            simpa only [BitScreenTraffic.receipt,ite_eq_left room,got,ite_eq_right good,c'] using hit
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj end')
          have wy := wfit.exit (.discarded c' : ScanResult N a) fit ⟨ok',rows⟩
          have bill := layer_pay (live k N a cap c s (j::js)) (closed (.discarded c' : ScanResult N a))
            (ScreenReport.privateInput k N j s.remaining) (ScreenReport.privateOutput r) true false
            (prepareFare cap W) (reportFare N W) (5*B+10) (by have := wfit.work;omega)
          refine ⟨v,bitsEq,((Suspend.go (active:=false) pr draw call).travel (BitTape.Private.Source.active_ne _)).mono ?_⟩
          simp only [BitScreenTraffic.receipt,ite_eq_left room,got,ite_eq_right good,trace_single,
            List.length_cons,Nat.add_mul,Nat.one_mul]
          unfold c' at bill
          unfold Suspend.overhead Suspend.roundFee at *
          omega
    · have end' : some (.stopped (.visit j),bits)=some (o,t) := by
        simpa only [BitScreenTraffic.receipt,ite_eq_right room] using hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj end')
      have pr := prepare_empty k N a cap c s j js room W (wfit.band j)
      have run := stop_visit k N a cap c s j js
      have wx := wfit.live fit c ok rows s (j::js) len
      have wy := wfit.exit (.stopped (.visit j) : ScanResult N a) fit trivial
      have bill := layer_pay (live k N a cap c s (j::js)) (closed (.stopped (.visit j) : ScanResult N a))
        .nil .nil false false (prepareFare cap W) 35 (5*B+10) (by simp only [TreeIO.nil_width]; have := wfit.work;omega)
      refine ⟨[],rfl,((Suspend.idle (active:=false) P pr run).travel (BitTape.Private.Source.active_ne _)).mono ?_⟩
      simp only [BitScreenTraffic.receipt,ite_eq_right room,trace_nil,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_zero]
      unfold Suspend.overhead Suspend.roundFee at *
      omega

end BitTape.Private.Screens

/-! Bound all live screen packets by the actual initialized widths.
The reserve is charged to the reports independently of these bounds. -/
noncomputable section
namespace BitTape.Private.Screens
open BitXCode (T num)
open MainPrivateScreenScan (Caps Counts ScanResult printedOrder)
open MainPrivateScreenReports (State)
open BitYBackend (Rate Cost)
open TreeIO (width state)
open BitYPrivate (traceCost)
set_option maxHeartbeats 3800000
set_option maxRecDepth 27000

def packetWidth (k N W : ℕ) :=
  1000*(k.size+N.size+W+1)+shape N+reportWidth N+
    3*width BitYVisit.select+prepareFare ⟨fun _=>0,0,0⟩ W+reportFare N W+finalFare N W+100

private theorem counts_width {c : Counts} {W : ℕ} (x : ∀ i,(c.visits i).size≤W)
    (y : c.launches.size≤W) (z : c.rows.size≤W) :
    width (Capture.counts c)≤28*W+width BitYVisit.select+16 := by
  have bound (a : ℕ) (h : a.size≤W) : width (num a)≤4*W+1 := by have := Genus.width_num a; omega
  have h₀ := bound _ (x 0)
  have h₁ := bound _ (x 1)
  have h₂ := bound _ (x 2)
  have h₃ := bound _ (x 3)
  have h₄ := bound _ (x 4)
  have a := bound _ y
  have b := bound _ z
  simp only [Capture.counts,BitYVisit.reader,BitYVisit.fields,TreeIO.pair_width,TreeIO.nil_width]
  omega

private theorem caps_width {cap : Caps} {W : ℕ} (x : ∀ i,(cap.visits i).size≤W)
    (y : cap.launches.size≤W) (z : cap.rows.size≤W) :
    width (Capture.config cap)≤28*W+width BitYVisit.select+16 := by
  have b := counts_width (c:=⟨cap.visits,cap.launches,cap.rows⟩) x y z
  simp only [Capture.config,Capture.counts,TreeIO.pair_width,TreeIO.nil_width] at *
  omega

theorem ids_width (js : List (Fin 5)) : width (ids js)≤14*js.length+1 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have n := Genus.width_num j.val
    have small := Nat.size_le_size (show j.val≤4 by omega)
    rw [show Nat.size 4=3 by decide] at small
    change width (.pair (num j.val) (ids js))≤14*(js.length+1)+1
    simp only [TreeIO.pair_width,Nat.mul_succ]
    omega

private theorem num_bound {a N : ℕ} (h : a≤N) : width (num a)≤4*N.size+1 :=
  (Genus.width_num a).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size h)) _)

theorem local_widths (k N : ℕ) (cap : Caps) (W : ℕ)
    (wv : ∀ i,(cap.visits i).size≤W) (wl : cap.launches.size≤W) (wr : cap.rows.size≤W) :
    LocalWidths k N cap W (packetWidth k N W) := by
  have caps := caps_width wv wl wr
  have counts (c : Counts) (v : BitYPrivate.joinedInvariant cap c) (h : c.rows≤cap.rows) :=
    counts_width (fun i=>(Nat.size_le_size (v.1 i)).trans (wv i)) ((Nat.size_le_size v.2).trans wl)
      ((Nat.size_le_size h).trans wr)
  have k' := Genus.width_num k
  have n' := Genus.width_num N
  constructor
  · exact wv
  · exact wl
  · intro a ha c hc rows s js len
    have cw := counts c hc rows
    have st := state_width s ha
    have jsw := ids_width js
    have wa := num_bound ha
    simp only [live,TreeIO.pair_width,packetWidth,prepareFare]
    omega
  · intro _ _ _ fit ok
    exact (report_width fit ok).trans (by unfold packetWidth; omega)
  · intro i a h
    have ir := Genus.width_num i.val
    have small := Nat.size_le_size (show i.val≤4 by omega)
    rw [show Nat.size 4=3 by decide] at small
    have ar := num_bound h
    simp only [ScreenReport.privateInput,TreeIO.pair_width,packetWidth]
    omega
  · intro a r fit valid
    cases r with
    | discarded c =>
      have c := counts c valid.1 valid.2
      have tr : width (.tag 0)≤5 := by decide
      simp only [closed,TreeIO.pair_width,packetWidth]
      omega
    | stopped r =>
      cases r with
      | raw | launch =>
        have t : width (.tag 1)+width (.tag 2)≤10 := by decide
        simp only [closed,reason,TreeIO.pair_width,TreeIO.nil_width,packetWidth]
        omega
      | visit j =>
        have h := Genus.width_num j.val
        have s := Nat.size_le_size (show j.val≤4 by omega)
        rw [show Nat.size 4=3 by decide] at s
        have t : width (.tag 0)+width (.tag 1)≤8 := by decide
        simp only [closed,reason,TreeIO.pair_width,packetWidth]
        omega
    | launch c s h =>
      have c := counts c valid.1 valid.2
      have sw := state_width s fit
      have ff : width (BitYPrivate.factorsTree s.factors)≤width (BitYScreen.stateTree s) :=
        Source.width_left (BitYScreen.stateTree s)
      have t : width (.tag 2)≤7 := by decide
      simp only [closed,TreeIO.pair_width,packetWidth]
      omega
  · unfold packetWidth prepareFare
    omega

end BitTape.Private.Screens

/-! The screened slot's ordinary head work has rate zero. The fee
for each actually entered report goes to its screen reserve. -/
noncomputable section
namespace BitTape.Private.Screens
open MainPrivateScreenScan (Caps Counts ScanResult printedOrder)
open MainPrivateScreenReports (State)
open BitYBackend (Rate Cost)
open BitYPrivate (traceCost)
open TreeIO (state)
set_option maxHeartbeats 3700000

def price (k N W : ℕ) :=
  6*fee (5*packetWidth k N W+10)+1

theorem exec (P : Draw.Block Pair.Port) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {k N a d W : ℕ} {cap : Caps} (law : ScreenReport.PrivateSpec P d)
    (pos : 0<N) (fit : a≤N) (wv : ∀ i,(cap.visits i).size≤W) (wl : cap.launches.size≤W) (wr : cap.rows.size≤W)
    (c : Counts) (ok : BitYPrivate.joinedInvariant cap c) (rows : c.rows≤cap.rows) (s : MainPrivateScreenReports.State a)
    {bits t : List Bool} {o : ScanResult N a}
    (hit : (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c s bits).result=some (o,t)) :
    ∃ u, bits=u++t ∧ (block P).Exec (state (live k N a cap c s printedOrder) true)
      (state (closed o) false) u
      (price k N W+traceCost (ScreenReport.privateCost d k N)
        (BitScreenTraffic.receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c s bits)) := by
  obtain ⟨u,eq,run⟩ := screenTravel P rh grh law pos fit (local_widths k N cap W wv wl wr)
    printedOrder (by decide) c ok rows s hit
  exact ⟨u,eq,(run.exit rfl).mono (by unfold price; rw [show printedOrder.length=5 by decide]; omega)⟩

theorem rate {X : ℕ→Type} (k : ℕ) {W : Cost X} (w : Rate 0 W) :
    Rate 0 (fun N x=>price k N (W N x)) := by
  have s := Rate.bits (X:=X)
  have c := Rate.c (X:=X)
  have shape : Rate (X:=X) 0 (fun N _=>shape N) :=
    (((((c 8).left s).add (c 4)).left s).add ((c 4).left s)).add (c 40)
  have vol := ((c 5).left s).add (c 4)
  have report : Rate (X:=X) 0 (fun N _=>reportWidth N) :=
    ((((c 64).left (s.add (c 1))).left vol).add (vol.left BitYScreen.extract_rate)).add (c 5)
  have prepare := ((c 50).left w).add (c 400)
  have tally := ((c 5).left (((c 40).add ((c 15).left w)).add (c 500))).add (c 30)
  have reply := ((BitYScreen.update_rate.add BitYScreen.pass_rate).add tally).add (c 800)
  have done := (BitYScreen.ready_rate.add ((c 60).left w)).add (c 600)
  have all := (((c 1000).left ((((c k.size).add s).add w).add (c 1))).add shape).add report
  have big := ((((all.add (c (3*TreeIO.width BitYVisit.select))).add prepare).add reply).add done).add (c 100)
  have fixed := (((c 5).left big).add (c 10)).add (c 2)
  exact ((c 6).left (fixed.pow _)).add (c 1)

end BitTape.Private.Screens
#print axioms BitTape.Private.Screens.exec
