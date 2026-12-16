module

public import BitTapeProbeCacheRead
public import BitTapeProbeDigits

@[expose] public section

/-! Model of the closed table, with exactly the two lookup tariffs
used in the original private and public continuations. -/
noncomputable section
namespace BitTape.Probe.Cache
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYProbeCount (access)
open BitYFamily (slot Lookups)
open NativeMixedLedger (FieldSlot)
open TreeIO (width)
set_option maxHeartbeats 2200000
set_option maxRecDepth 38000
set_option synthInstance.maxSize 32000
variable {k N m b : ℕ}
open BitTape.PreHit
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open NativeProbeIdealField (Population count)
open NativeInitializedField (Proposal)
open BitXCode (residue)
open BitYFlag (PricedProbe)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
open Filter
variable {n w : ℕ} {P : Proposal N n}

def item (y : Population P w) :=
  T.pair (num y.val.p) (.pair .nil (.pair (residue y.val.p y.val.r) .nil))

theorem correct_item (y : Population P w) :
    BitYProbeCount.RPopulation P w y (item y) :=
  ⟨rfl,rfl,rfl,rfl,trivial⟩

abbrev Load (k N : ℕ) [NeZero N] := Main.Loaded k N (mainIndex N) (auxiliaryIndex k N)
def room (N : ℕ) := space N.size (span (N.size^8) (8*primeBits N+7))

theorem room_rate {X : ℕ → Type} : Rate (X:=X) 0 (fun N _ => room N) := by
  have s := Rate.bits (X:=X)
  have h : Rate (X:=X) 0 (fun N _ => primeBits N) := ((s.pow 7).pow 8).add (.c 1)
  have t := ((Rate.c 8).left h).add (.c 7)
  have d := ((s.pow 8).left (((Rate.c (width dispatch)).add t).add (.c 2))).add (.c 1)
  exact (((Rate.c (width choose)).add d).add
    ((s.left (((Rate.c (width dispatch)).add d).add (.c 2))).add (.c 1))).add (.c 2)

variable [NeZero N] (l : Load k N) (x : l.D.Probes)
def data := bank (fun i => vec (fun j => item (x i j)))
def packet (u : List Bool) := T.pair (header k N u) (data l x)

theorem fast : Lookups (PricedProbe l.D.P) (access N.size+15) x (data l x) := by
  intro i
  refine ⟨_,read_bank (fun i => vec (fun j => item (x i j))) i,?_⟩
  intro j
  exact ⟨_,read_vec (fun j => item (x i j)) j,correct_item _⟩

theorem small (geo : FieldsSmall k N) : width (data l x) ≤ room N := by
  apply bank_width
  intro i
  apply le_trans (vec_width _ (b:=8*primeBits N+7) ?_)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (geo l x i).1) _
  intro j
  have h := (geo l x i).2 j
  simp only [digits,item,TreeIO.pair_width,TreeIO.nil_width] at *
  omega

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.fast
#print axioms BitTape.Probe.Cache.small
