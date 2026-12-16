module

public import BitYSetupTables

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section


def capture (body record : T) := T.mk (.literal body) record

def probe (input length record addr bits : T) : T :=
  .app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
    (code reportProgram) input) length) (capture degree record)) (capture absent record))
    (capture form record)) (.literal .nil)) (capture metadata record)) (.literal .nil))
    (.literal .nil)) addr) bits

def ctx (N n m : ℕ) (r ρ : T) (A : ℕ) (bits : List Bool) :=
  let s := σ N n m r
  env reportProgram ρ N N.size (.pair degree s) (.pair absent s)
    (.pair form s) (.pair metadata s) A bits

variable {N n m K B L A : ℕ} {p : Records n m} {r : T}

theorem invoke {input length record addr tape ρ v : T} {a b c d e z : ℕ}
    {bits : List Bool} (hN : Within input ρ (num N) a)
    (hl : Within length ρ (num N.size) b)
    (hs : Within record ρ (σ N n m r) c) (ha : Within addr ρ (num A) d)
    (ht : Within tape ρ (.bits bits) e)
    (run : Within (driver reportProgram) (ctx N n m r ρ A bits) v z) :
    Within (probe input length record addr tape) ρ v (a+b+4*c+d+e+z+40) := by
  refine (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app (Within.app (Within.app (Within.app .lam hN .lam) hl .lam)
    (Within.literal.mk hs) .lam) (Within.literal.mk hs) .lam) (Within.literal.mk hs) .lam)
    .literal .lam) (Within.literal.mk hs) .lam) .literal .lam) .literal .lam) ha .lam) ht run).mono ?_
  omega

def peak {s : ℕ} (f : FieldSlot s → ℕ) := Finset.univ.sup f

theorem below {s : ℕ} (f : FieldSlot s → ℕ) (i : FieldSlot s) : f i ≤ peak f :=
  Finset.le_sup (f:=f) (Finset.mem_univ i)

theorem every (installed : reportProgram=reportCode) (size : p.2.length=N.size)
    (h : Rows n m p r)
    (P : ∀ i : FieldSlot N.size, Proposal N (levels n m i))
    (same : ∀ i, recordForm p size i=(P i).form)
    (ok : Correct) (A : ℕ) (bits : List Bool) (ρ : T) :
    let F := recordForm p size
    let a := cache N F (width N)
    let cert := BitPrivateInitializedSlot.cache_eq P F same (width N)
    ∃ v z L K, Installed p size r L K ∧
      Within (driver reportProgram) (ctx N n m r ρ A bits) v z ∧
      RRun (Lookups (Q P) (access N.size+15))
        (BitProbePaidCursor.family P F same a cert ok A bits) v := by
  let F := recordForm p size
  let a := cache N F (width N)
  let cert := BitPrivateInitializedSlot.cache_eq P F same (width N)
  obtain ⟨K,hf⟩ := forms size h
  let maxBit := fun i => Finset.univ.sup (fun j => (F i j).natAbs.size)
  let B := peak maxBit
  have bound (i : FieldSlot N.size) (j : Fin (levels n m i+2+1)) :
      (F i j).natAbs.size ≤ B :=
    (Finset.le_sup (f:=fun t => (F i t).natAbs.size) (Finset.mem_univ j)).trans (below maxBit i)
  let L := cost N n m B K
  have tab := tables hf bound le_rfl
  let V := fun i => reportFee N (levels n m i) (a i).precision A K B
      (rawFee N (levels n m i) (a i).precision)
  let s := σ N n m r
  have resident : Resident P F same a cert ok A (.pair degree s) (.pair absent s)
      (.pair form s) (.pair metadata s) L (peak V) := by
    intro i
    obtain ⟨u,v,w,d,b,f,y,rw,c⟩ := tab i
    exact ⟨u,v,w,d,b,f,y,rw,fun _ => installed_ready installed rw c (bound i) (below V i)⟩
  obtain ⟨v,run,hv⟩ := BitYFamily.run P F same a cert ok A resident
    (below (fun i => fieldPrice N (levels n m i) A (F i) (a i) 220 (peak V)))
    (below (fun i => BitProbePaidCursor.fieldCap A N (F i) (a i))) ρ bits
  exact ⟨v,_,L,K,tab,run,hv⟩

end
end BitYSetup
#print axioms BitYSetup.every
