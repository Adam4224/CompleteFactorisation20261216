module

public import BitTapePrivateBootCode
public import BitTapePrivateScreensRun
public import BitTapePrivateLogBounds
public import BitTapeSupplyBlock
import all BitTapePrivateScreensRun

@[expose] public section

/-! Uniform geometry for a private slot. A single regenerated configuration
bounds all counters. Monotonicity in the remaining fuel and count limits
keeps the packet short at every reachable entry and on every resume. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open MainPrivateScreenScan (Caps Counts)
open KalaiClassLaw (Reduced)
open BitYBackend (Rate Cost)
open BitYPrivate (joinedInvariant rowTree pairCodeTree)
open BitPrivateInitializedSlot (raw)
open TreeIO (width)
open BitTape.Probe.Cache (Prepared Load)
open Filter
open Screens (packetWidth shape reportWidth)
open private counts_width from BitTapePrivateScreensRun
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 120000
variable {k N W C : ℕ}

structure Geometry (k N : ℕ) (ctx : T) (cap : Caps) (W : ℕ) : Prop where
  context : width ctx ≤ W
  visits : ∀ i,(cap.visits i).size ≤ W
  launches : cap.launches.size ≤ W
  rows : cap.rows.size ≤ W
  counts : ∀ c, joinedInvariant cap c → c.rows ≤ cap.rows → width (Capture.counts c) ≤ W
  model : ∀ (I : Reduced N) h b (c : Counts), h+b ≤ raw k N → joinedInvariant cap c → c.rows ≤ cap.rows →
    width (.pair (packet N (.ofAccepted I) cap h b c) ctx) ≤ W
  row : ∀ r : PrivateChronological.Row N, (∃ J : Reduced N, r.endpoint=.ofAccepted J) → width (rowTree r) ≤ W
  screens : Screens.LocalWidths k N cap W (Screens.packetWidth k N W)
  bits : N.size ≤ W
  key : k.size ≤ W
  fuel : (raw k N).size ≤ W
  limits : width (config cap) ≤ W

theorem packet_rate {X : ℕ→Type} (k : ℕ) {W : Cost X} (w : Rate 0 W) :
    Rate 0 (fun N x=>packetWidth k N (W N x)) := by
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
  exact big

def extent (k N C : ℕ) := 1000*(k.size+N.size+Supply.size k N+C+width BitYVisit.select+1)

theorem extent_rate (late : 15≤k) {X : ℕ→Type} {c : Cost X} (rate : Rate 0 c) :
    Rate 0 (fun N x=>extent k N (c N x)) :=
  (Rate.c 1000).left ((((((Rate.c k.size).add Rate.bits).add (Supply.size_rate late)).add rate).add
    (Rate.c (width BitYVisit.select))).add (Rate.c 1))

theorem cap_bound {cap : Caps} (z : width (config cap)≤ C) :
    (∀ i,(cap.visits i).size≤ C) ∧ cap.launches.size≤ C ∧ cap.rows.size≤ C := by
  simp only [config,BitYVisit.reader,BitYVisit.fields,TreeIO.pair_width] at z
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := Source.num_lower (cap.visits i)
    fin_cases i <;> norm_num at h ⊢ <;> omega
  · have := Source.num_lower cap.launches
    omega
  · have := Source.num_lower cap.rows
    omega

theorem sufficient {ctx : T} {cap : Caps} (pos : 0<N) (x : width ctx≤ Supply.size k N)
    (z : width (config cap)≤ C) (rawSize : (raw k N).size≤ C) :
    Geometry k N ctx cap (extent k N C) := by
  obtain ⟨bands,l,r⟩ := cap_bound z
  have fit (c : Counts) (ok : joinedInvariant cap c) (rows : c.rows ≤ cap.rows) :
      width (Capture.counts c)≤28*C+width BitYVisit.select+16 :=
    counts_width (fun i=>(Nat.size_le_size (ok.1 i)).trans (bands i))
      ((Nat.size_le_size ok.2).trans l) ((Nat.size_le_size rows).trans r)
  have a : C≤ extent k N C := by unfold extent;omega
  have v := fun i=>(bands i).trans a
  refine ⟨by unfold extent;omega,v,l.trans a,r.trans a,?_,?_,?_,
    Screens.local_widths k N cap _ v (l.trans a) (r.trans a),by unfold extent;omega,
    by unfold extent;omega,rawSize.trans a,z.trans a⟩
  · intro c ok rows
    apply (fit c ok rows).trans
    unfold extent;omega
  · intro I h b c fuel ok rows
    have w := fit c ok rows
    have g := Class.width_returned (some I)
    simp only [Class.returned,TreeIO.pair_width] at g
    have hh := Nat.size_le_size (show h≤ raw k N by omega)
    have hb := Nat.size_le_size (show b≤ raw k N by omega)
    have un := Genus.width_num N
    have uh := Genus.width_num h
    have ub := Genus.width_num b
    simp only [packet,TreeIO.pair_width,extent]
    omega
  · rintro t ⟨J,eq⟩
    have j := Class.class_width J
    have h := Log.scalar_width (r:=t) (i:=0) pos (by rw [eq];exact j.1) (by rw [eq];exact j.2)
    rw [TreeIO.pair_width,show (0:ℕ).size=0 from rfl] at h
    unfold extent;omega

theorem geometry (late : 15≤k) :
    ∃ W : ℕ→ℕ, Rate (X:=fun _=>Unit) 0 (fun N _=>W N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool),
        u.length ≤ Opening.limit k N → Prepared l x u → Geometry k N (Boot.ctx l x u) (Boot.cap l) (W N) := by
  obtain ⟨C,rate,cost⟩ := Config.config_ready late
  refine ⟨fun N=>extent k N (C N),extent_rate late rate,?_⟩
  filter_upwards [cost,Probe.fields_small late] with N conf geo
  intro nz l x u short ready
  have size := (conf l x u ready).2
  change width (.pair (num (raw k N)) (.pair (config (Boot.cap l))
    (.pair (num l.D.z.val.1.1) (num l.D.z.val.1.2)))) ≤ C N at size
  simp only [TreeIO.pair_width] at size
  have n := Source.num_lower (raw k N)
  exact sufficient l.pos (Supply.ctx_size l x geo short) (by omega) (by omega)

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.geometry
