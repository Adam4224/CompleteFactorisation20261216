module

public import FifthPrintedStoppedSource
public import AuxiliaryPrintedProfile

@[expose] public section

/-! Astra 6.2. Stopped-counter theorem at the printed auxiliary
inverse probability. The per-history recognition odds are explicit. -/
noncomputable section
namespace AuxiliaryStoppedQuota
open Finset Real CommonField FifthPrintedStoppedSource
open AuxiliaryPrintedProfile AuxiliaryPrintedScales
open scoped Classical BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 2600000

/-- Exact rational version of the auxiliary dyadic exponent. -/
def inverse (N : ℕ) : ℕ :=
  2^⌈(OneNorm.Auxiliary.budget:ℚ)*(time d N:ℚ)/OneNorm.Auxiliary.degreeScale⌉₊

def raw (N : ℕ) : ℕ := 4096*(128*FifthPrintedRawQuota.repeats N+FifthPrintedRawQuota.repeats N)*inverse N
def algebraic (N : ℕ) : ℕ := 4096*inverse N*FifthPrintedRawQuota.repeats N
def verified (N : ℕ) : ℕ := 128*FifthPrintedRawQuota.repeats N

theorem fromOdds (coins : List U) (trial : History→U→Trial) (step : History→U→History)
    (N : ℕ) (h : History)
    (candidate : ∀x,CommonField.mass coins
      (fun u => Quotas.rate 31 (stream Trial.candidateMark (trial x u)))≤31*coins.length)
    (invocation : ∀x,CommonField.mass coins
      (fun u => Quotas.rate (8*inverse N-1) (stream Trial.invocationMark (trial x u)))≤
        (8*inverse N-1)*coins.length)
    (rawOdds : ∀x,coins.length≤(512*inverse N)*CommonField.mass coins
      (fun u => CommonField.flag (trial x u).candidateMark)) :
    16*2^N.size*(N.size+1)*stoppedFailures coins trial step (raw N) (algebraic N) (verified N) h
      ≤coins.length^(raw N) := by
  let L := FifthPrintedRawQuota.repeats N
  let a := inverse N
  let R := raw N
  let c := fun x u => stream Trial.candidateMark (trial x u)
  let i := fun x u => stream Trial.invocationMark (trial x u)
  let z := fun x u => (trial x u).candidateMark
  have apos : 0<a := Nat.pow_pos (by decide)
  have hs := Quotas.quotaSizes a a L
  have ai : 8*a-1+1=8*a := by omega
  have araw : 2*(512*a)*(4*(128*L+L))=R :=
    hs.2.2.trans (by dsimp only [R,raw,a];ac_rfl)
  have cB := Quotas.manyMarks coins c step 31 R (4*L) h candidate
  have iB := Quotas.manyMarks coins i step (8*a-1) R (512*L) h invocation
  have rB := Quotas.rawBlocks coins z step (512*a) (4*(128*L+L)) (128*L) h (by omega) rawOdds
  rw [show 31+1=32 by decide,hs.1] at cB
  rw [ai,hs.2.1] at iB
  rw [araw] at rB
  have all := Quotas.quotaUnion (2^N.size) (N.size+1) L _ _ _ _ (counselBits N) cB iB rB
  exact (Nat.mul_le_mul_left (16*2^N.size*(N.size+1))
    (stoppedUnion coins trial step R (4096*a*L) (128*L) h)).trans all

end AuxiliaryStoppedQuota
#print axioms AuxiliaryStoppedQuota.fromOdds
