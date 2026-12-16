module

public import BitTapeProbeLookup
public import BitTapeProbeFit
public import BitYSparseFields

@[expose] public section

/-! A probe may have many trial rejections, but its prime and root
have polynomial bit width. The fixed physical query recovers exactly
the requested pair using no new random bits. -/
noncomputable section
namespace BitTape.Probe
open BitXCode (T num)
open BitYCost (Within Call)
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYBackend (Rate)
open BitYSetup (σ Assembled sizeFast)
open BitTape.Opening (head parser bill reader record)
open NativeLiteralPrimeTest (test correct)
open FairStoppedSuffix (Reader)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 32000
variable {k N K q : ℕ} {u w t : List Bool}
open BitTape.PreHit
open BitXCode (RRun Rel)
open BitYFamily (Lookups slot)
open BitYFlag (PricedProbe)
open BitYProbeCount (access)
open NativeMixedLedger (FieldSlot)
open NativeProbeIdealField (count)

open TreeIO (width)
open BitXCode (residue)
open NativeProbeIdealField (Population)
open NativeInitializedField (Proposal)
open Opening (limit)

theorem width_residue {p : ℕ} (z : ZMod p) (h : p.Prime) :
    width (residue p z) ≤ 4*p.size+1 := by
  cases p with
  | zero => exact (Nat.not_prime_zero h).elim
  | succ p =>
    have s := Nat.size_le_size (ZMod.val_lt z).le
    exact (Genus.width_num z.val).trans (by omega)

def primeBits (N : ℕ) := (N.size^7)^8+1
def FieldsSmall (k N : ℕ) :=
  ∀ [NeZero N] (l : Main.Loaded k N (mainIndex N) (auxiliaryIndex k N)) (x : l.D.Probes)
    (i : FieldSlot N.size), count (l.D.P i) ≤ N.size^8 ∧
      ∀ j, width (digits (x i j)) ≤ 8*primeBits N+3

theorem fields_small (late : 15≤k) : ∀ᶠ N : ℕ in atTop, FieldsSmall k N := by
  filter_upwards [BitYSparse.geometry_data late] with N geo
  intro nz l out i
  obtain ⟨dh,coeff⟩ := geo _ _ l.dn l.dm l.D i
  refine ⟨PhysicalProbeSourceLaw.singleCap _ l.large dh coeff,?_⟩
  intro j
  have prec := PhysicalProbePrecisionBound.precisionBound (l.D.P i) (LateUniformProbeFamily.width N)
    l.large dh coeff le_rfl
  have upper := (Finset.mem_Ioc.mp (NativePhysicalPrepared.probe_band (l.D.P i)
    (LateUniformProbeFamily.drawn l.D.P out i j))).2
  have h := Nat.size_le_size upper
  rw [ProbePrintedWindow.xNat,Nat.size_pow] at h
  have g : (out i j).val.p.size ≤ primeBits N :=
    h.trans (Nat.add_le_add_right (Nat.pow_le_pow_left prec 8) 1)
  have a := Genus.width_num (out i j).val.p
  have b := width_residue (out i j).val.r (out i j).val.prime
  unfold digits
  rw [TreeIO.pair_width]
  omega

def span (N sz t : ℕ) :=
  4*N.size+4*N.size^8+4*t+sz+10

theorem span_le (i : FieldSlot N.size) {j t : ℕ} (small : j≤N.size^8)
    (len : u.length≤limit k N) (le : w.length≤t) :
    width (request (N:=N) (header k N u) w i j) ≤ span N (size k N) t := by
  have b : width (header k N u)≤ size k N :=
    (Opening.buffer_size k N u).trans (by unfold size;omega)
  have s : width (slot i) ≤ 4*N.size+3 := by
    cases i with
    | none => simp [slot]
    | some f =>
      rw [slot,TreeIO.pair_width,TreeIO.nil_width]
      have := Genus.width_num f.val
      have := BitYSparse.self_size f.val
      omega
  have a := Genus.width_num j
  have := BitYSparse.self_size j
  have d := Genus.width_bits w.reverse
  rw [List.length_reverse] at d
  unfold span request ScanReader.buffer
  rw [TreeIO.pair_width,TreeIO.pair_width,TreeIO.pair_width]
  omega

end BitTape.Probe
#print axioms BitTape.Probe.fields_small
#print axioms BitTape.Probe.span_le
