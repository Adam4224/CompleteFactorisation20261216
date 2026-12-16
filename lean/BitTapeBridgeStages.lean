module

public import BitTapeBridgeJoin
public import BitTapeBridgeRate
public import BitTapePrivateCaptureContract
public import BitTapeProbeCacheRest

@[expose] public section

/-! Three paths from a loaded packet. Both immediate private factors
and factors from the public queue leave one compact answer. The last
path enters the solver, keeping its exact unconsumed suffix. -/
noncomputable section
namespace BitTape.Bridge
open BitXCode (T num)
open BitTape.Compact (bin)
open BitTape.Probe.Cache (Load packet Prepared)
open Probe
open Packing
open TreeIO (width tape)
open PreHit.Main (Stage)
open ReachedVerifiedFactorOutput (Factor)
open BitYBackend (Final)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 250000
set_option maxRecDepth 42000

def localBlock (P : Draw.Block Private.Port) (D : Block Once.Port)
    (Q : Draw.Block Queue.Port) := action P Base.block D Q Supply.block
def block (P : Draw.Block Private.Port) (D : Block Once.Port)
    (Q : Draw.Block Queue.Port) (T : Block Packing.Wide) :=
  join (localBlock P D Q) T

variable {k N W M L K J H : ℕ} {cost : ℕ→ℕ→ℕ}
  {P : Draw.Block Private.Port} {Q : Draw.Block Queue.Port}
  {D : Block Once.Port} {T' : Block Packing.Wide}
  {u w tail : List Bool} {d : Factor N}

theorem nonempty (d : Factor N) : bin d.val ≠ [] := by
  intro e
  have g := congrArg List.length e
  rw [Compact.bin_len,List.length_nil] at g
  have safe : BitXHeap.Safe N d.val := d.property
  have := Nat.size_pos.mpr (Nat.lt_trans Nat.zero_lt_one safe.1)
  omega

variable [NeZero N] {l : Load k N} {x : l.D.Probes}

theorem send {n : ℕ} {xs : List Bool}
    (hit : (localBlock P D Q).Exec (cold (Cache.output k N (packet l x u)) (packet l x u))
      (direct (Cache.output k N (packet l x u)) (bin d.val)) xs n)
    (pref : xs <+: w) (pay : n+4 ≤ bill cost k N W M L K H J) :
    Cache.Direct (block P D Q T') (Cache.loaded l x u) N w (bill cost k N W M L K H J) :=
  ⟨_,xs,d.val,(join_direct hit (nonempty d) T').mono pay,pref,d.property,rfl,rfl⟩

theorem clear_price {ctx : T} {b : Private.Capture.Books} {s : ℕ}
    (fit : width ctx ≤ Supply.size k N) (sm : s.size ≤ N.size+3) (hold : b.cells ≤ L) :
    4*width ctx+K+b.obs.length+1+labelCost cost k N (meter k N W M) L H+
      mass (cargo ctx (bin s) b)+40 ≤ bill cost k N W M L K H J := by
  simp only [mass,cargo,Private.Capture.Books.cells,bill,Compact.bin_len,TreeIO.tape_len] at *
  omega

theorem fast_exit (fit : width (packet l x u) ≤ Supply.size k N)
    (hit : Private.Capture.Direct P (packet l x u) d w tail L K) :
    Cache.Direct (block P D Q T') (Cache.loaded l x u) N w (bill cost k N W M L K H J) := by
  obtain ⟨xs,s,b,h,sm,hold,run⟩ := hit
  have go := first_direct Base.block D Q Supply.block (s:=bin s) (b:=b) (flag:=[.bit false])
    (x:=packet l x u) (Cache.output k N (packet l x u)) run (nonempty d)
  have g := clear_price (K:=K) (W:=W) (M:=M) (J:=J) (H:=H) (cost:=cost) fit sm hold
  apply send go ⟨tail,h.symm⟩
  simp only [List.length_singleton]
  omega

def BaseReady (l : Load k N) (x : l.D.Probes) (u : List Bool) :=
  (BitAuxiliaryNumberSchedule.mount k N).base.size ≤ N.size ∧
  Base.block.Exec (Once.bank (tape (packet l x u)) [])
          (Once.bank (tape (packet l x u)) (bin (BitAuxiliaryNumberSchedule.mount k N).base))
          (Base.price k N)

theorem second_exit (spec : Demand.Spec D cost) (mono : Demand.Mono cost)
    (fit : width (packet l x u) ≤ Supply.size k N) (b : BaseReady l x u)
    (p : (l.stage x w).Panel) (hit : Private.Capture.Panel P (packet l x u) p w W L K)
    (reply : ∃ a, p.middle=a++tail ∧
        Q.Exec (Queue.initial (packet l x u) (tags p))
          (Queue.output (N:=N) (s:=(BitPublicPivotCursor.draws (l.stage x w).D).length) (packet l x u) (.factor d.val d.property)) a H) :
    Cache.Direct (block P D Q T') (Cache.loaded l x u) N w (bill cost k N W M L K H J) := by
  obtain ⟨xs,h,run,sm,hold,fitrows,_⟩ := hit
  obtain ⟨a,e,read⟩ := reply
  let c := Cache.output k N (packet l x u)
  have lead : W ≤ meter k N W M := by unfold meter;omega
  have req := process_log (B:=Q) (M:=meter k N W M) (C:=L)
    (ps:=[]) (flag:=[]) (d:=bin d.val) spec mono c p
    (fun r hr=>(fitrows r hr).trans lead) hold
    (b.1.trans (by unfold meter;omega)) b.2 read
  have proc := finish_direct Supply.block c (load (packet l x u) p) req (nonempty d)
  have go := follow_up (x:=packet l x u) (b:=books p) (s:=bin p.start) (flag:=[.bit true])
    c run proc
  have g := clear_price (b:=books p) (K:=K) (W:=W) (M:=M) (J:=J) (H:=H)
    (cost:=cost) (L:=L) fit sm hold
  apply send go
  · exact ⟨tail,by rw [List.append_assoc,←e,←h]⟩
  · simp only [List.length_singleton,load]
    omega

end BitTape.Bridge
#print axioms BitTape.Bridge.fast_exit
#print axioms BitTape.Bridge.second_exit
