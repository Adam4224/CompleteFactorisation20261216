module

public import BitTapeBridgeLocal
public import BitTapePackContracts
public import BitTapePublicHeader
public import BitTapeBridgeBase

@[expose] public section

/-! The demand scan sees the actual numbered retained slots,
including repeats inside records. No separate slot read or retyping
pass is needed before packing the successful archive. -/
noncomputable section
namespace BitTape.Bridge
open BitXCode (T num)
open TreeIO (width tape)
open Compact (bin)
open Packing
open Probe.Cache (packet Load Prepared)
open BitYBackend (Final)
open PreHit.Main (Stage)
open BitPublicPivotDebit (needed)
open BitPublicFinalCursor (readSlotsWith_value)
open BitPrivateInitializedSlot (raw)
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1300000

theorem count {α : Type} (f : α → T) (xs : List α) :
    xs.length ≤ (batch f xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [batch,List.flatMap_cons,List.length_cons,List.length_append,Packing.segment,List.length_singleton] at ih ⊢
    omega

variable {k N M C K : ℕ} [NeZero N] {s : Stage k N}

def books (p : s.Panel) : Private.Capture.Books :=
  ⟨Private.Log.obs p.obs,Private.Log.kept p.kept,Private.Log.scalars p.scalars⟩
def load (x : T) (p : s.Panel) := cargo x (bin p.start) (books p)
def tags (p : s.Panel) := needed (k:=k) (N:=N) (BitAuxiliaryNumberSchedule.mount k N) p.log

def shortRows (p : s.Panel) (M : ℕ) :=
  ∀ r∈p.kept,width (.pair (num r.1) (Private.Log.recordsTree r.2)) ≤ M

theorem from_log (p : s.Panel) :
    retained p.log=Private.Log.kept p.kept := by
  have h := p.slots
  rw [readSlotsWith_value] at h
  rw [kept_eq,slots h]

theorem preflight (p : s.Panel) (ok : shortRows p M) (hold : (books p).cells ≤ C) :
    (∀ r∈p.log,width (privateTree r) ≤ M) ∧ p.log.length ≤ C := by
  have h := p.slots
  rw [readSlotsWith_value] at h
  constructor
  · intro r hr
    apply ok (r.1.val,r.2)
    rw [←slots h]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  · apply Nat.le_trans (count privateTree p.log)
    change (retained p.log).length ≤ C
    rw [from_log]
    unfold Private.Capture.Books.cells books at hold
    dsimp only at hold
    omega

variable {D : Block Once.Port} {B : Draw.Block Queue.Port} {cost : ℕ→ℕ→ℕ}
  {ctx : T} {u : List Bool}
def labelCost (cost : ℕ→ℕ→ℕ) (k N M C K : ℕ) := Base.price k N+1+cost M C+1+K

theorem process_log (spec : Demand.Spec D cost) (mono : Demand.Mono cost)
    (c : Local) (p : s.Panel) (ok : shortRows p M) (hold : (books p).cells ≤ C)
    (rate : (BitAuxiliaryNumberSchedule.mount k N).base.size ≤ M)
    (readBase : Base.block.Exec (Once.bank (tape ctx) [])
      (Once.bank (tape ctx) (bin (BitAuxiliaryNumberSchedule.mount k N).base)) (Base.price k N))
    {ps d flag : L}
    (go : B.Exec (Queue.initial ctx (tags p)) (Queue.bank [] (tape ctx) ps d flag) u K) :
    (requests Base.block D B).Exec (clearing c (load ctx p) [])
      (state c (load ctx p) [] flag [] ps d) u (labelCost cost k N M C K) := by
  obtain ⟨fit,cap⟩ := preflight p ok hold
  have dem := (spec (k:=k) (N:=N) (BitAuxiliaryNumberSchedule.mount k N) p.log fit rate).mono
    (mono M cap)
  rw [from_log] at dem
  exact requests_exec (K:=K) (B:=Base.block) (D:=D) (Q:=B) (ps:=batch num (tags p)) c
    (load ctx p) readBase dem go

theorem arrange_log (c : Local) (p : s.Panel) (ws : BitYSparse.PivotData s.D)
    (suffix : List Bool) (arrive : p.piv=some (.row ws,suffix)) (marks : List (ℕ×ZMod 2))
    {z : Final k N} (hc : z.call=p.call ws suffix arrive marks)
    (ha : z.start=p.start) (hs : z.scalars=p.scalars)
    (pay : Supply.block.Exec (Supply.initial ctx) (Supply.ready ctx z) K) :
    (distribute.subcall Supply.block).Exec
      (state c (load ctx p) [] [.bit true] [] (pivots ws) [])
      (bank (localTapes c (Order.Params.data N z) [] [.bit true]) (Packing.input z ctx)) K := by
  have arr := arrived p ws suffix arrive marks
  have pr : retained z.call.archive.privateRows=Private.Log.kept p.kept := by rw [hc];exact arr.1
  have py : pivots z.call.archive.pivotRows=pivots ws := by rw [hc];exact arr.2
  unfold Packing.input
  rw [pr,py,hs,ha]
  exact distribute_exec (S:=Supply.block) c (load ctx p) (pivots ws) [.bit true]
    (idx:=bin k) (n:=bin N) (raw:=bin (raw k N)) (mark:=bin z.call.mark)
    (den:=Rational.Build.Prepare.source z.call.F) (data:=Order.Params.data N z) pay

end BitTape.Bridge
#print axioms BitTape.Bridge.process_log
#print axioms BitTape.Bridge.arrange_log
