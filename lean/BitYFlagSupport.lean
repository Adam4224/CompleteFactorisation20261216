module

public import BitYFlagMetadata

@[expose] public section

/-! Width of the actual main and auxiliary draws from the accepted
finite sampler support, including every coefficient delivered by read. -/
namespace BitYFlagPhysical
open BitXCode BitYCost
open BitYFeasible (Small)
open BitYProbeCount (access RNumbers)
open BitYFamily (Lookups)
open BitYFlag (headCost Fits)
open BitYSetup.Field (formBits)
open BitYSetup.Field.Guard (read)
open BitYSeed (natural mainScaleCost auxScaleCost mainSize auxSize)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainHeight_eq auxiliaryHeight_eq)
open BitNumericalSetupCursor (mainScale auxScale mainScale_eq auxScale_eq)
open BitYBackend (Rate Cost)
open BitYFlagPublic (Visit)
open Filter
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers numbers_exact)
open LateUniformProbeFamily (width)
open LateOpenedFamilyBudget (levels)
open FifthIncoming (fieldPrimes offsets)
open FiniteGaussianCost (radius)
open FifthWindowCase (mainDegree)
open LateAuxiliarySchedule (fieldDegree)
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
noncomputable section
variable {k N n m : ℕ} {X : ℕ→Type}

def heights (k N : ℕ) := (mainHeight N).size + (auxiliaryHeight k N).size
def span (k N : ℕ) :=
  (radius (mainScale k N) N.size).size + (radius (auxScale N) N.size).size

theorem heights_small (k : ℕ) : Small Nat.size (heights k) :=
  (mainSize natural).width.add (auxSize (.const k) (.const k) natural).width

theorem span_small (k : ℕ) : Small Nat.size (span k) := by
  have w := ((Small.scale (w:=Nat.size)).pow 10).bits
  have a : Small Nat.size (fun N=>(radius (mainScale k N) N.size).size) :=
    ((mainScaleCost (.const k) natural).width.add w).mono (fun _=>BitYArithmetic.size_mul _ _)
  have b : Small Nat.size (fun N=>(radius (auxScale N) N.size).size) :=
    ((auxScaleCost natural).width.add w).mono (fun _=>BitYArithmetic.size_mul _ _)
  exact a.add b

theorem ranges {H q r : ℕ} (hq : q∈fieldPrimes H) (hr : r∈offsets H) :
    q.size≤H.size ∧ r.size≤H.size := by
  have rle := (Finset.mem_Ioc.mp hr).2
  exact ⟨Nat.size_le_size (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2,
    Nat.size_le_size (by omega)⟩

theorem values [NeZero N] (D : Data k N n m) (j : FieldSlot N.size) :
    let P := D.P j
    P.Q.size ≤ heights k N ∧ P.r.size ≤ heights k N ∧ P.tape.length=levels n m j+2 ∧
      ∀ i,(read P.tape i).natAbs.size≤ span k N := by
  unfold heights span
  rw [mainHeight_eq (NeZero.pos N),auxiliaryHeight_eq (NeZero.pos N),
    mainScale_eq k (NeZero.pos N),auxScale_eq]
  cases j with
  | none =>
    have mem := Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
    obtain ⟨q,r⟩ := ranges mem.1 mem.2
    obtain ⟨len,b⟩ := LateInternalNormArguments.actualSupport D.large D.env D.z.val D.z.property
    exact ⟨q.trans (Nat.le_add_right _ _),r.trans (Nat.le_add_right _ _),len,
      fun i=>(Nat.size_le_size (b i)).trans (Nat.le_add_right _ _)⟩
  | some i =>
    have mem := Finset.mem_product.mp (Finset.mem_sigma.mp (D.aux i).property).1
    obtain ⟨q,r⟩ := ranges mem.1 mem.2
    have h := (Finset.mem_sigma.mp (D.aux i).property).2
    have b := LateOpenedFieldColumns.auxSupport (n:=m) D.positiveBits (D.aux i).val.2 h
    have len := (LateInternalNormArguments.vectorSupport
      (σ:=AuxiliaryPrintedScales.noise N) (Nat.pow_pos (by decide)) D.positiveBits (m+2)
      (D.aux i).val.2 h).1
    exact ⟨q.trans (Nat.le_add_left _ _),r.trans (Nat.le_add_left _ _),len,
      fun j=>(Nat.size_le_size (b j)).trans (Nat.le_add_left _ _)⟩

end
end BitYFlagPhysical
set_option linter.hashCommand false in
#print axioms BitYFlagPhysical.values
