module

public import BitTapeEuclidSearch

@[expose] public section

/-! Discharge the loop's input conditions for every literal transcript
of exactly 2m scalars, including the identically zero transcript. -/
namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

open SparseRecoveryCodec (interpret oneCode codec_one zero_iff)
open SparseRecoveryEuclid (run interpret_run interpret_first interpret_second reversed_reads)
open BitSparseRecovery (fits actual_frame)
open Polynomial (X degree_X_pow degree_le_natDegree)
open scoped Polynomial
variable (s : Seed k) (pos : 0<k) (m : ℕ) (mp : 0<m)
variable (vs : PolyTape k) (len : vs.length=2*m)

include pos mp len in
theorem initial_facts :
    let x := SparseRecoveryEuclid.first k m
    let y := SparseRecoveryEuclid.second vs.reverse
    (interpret s y.rem).degree < (interpret s x.rem).degree ∧
    trim y.den=y.den ∧ ∃ z,run (seedWord s) m (2*m) x y=some z := by
  intro x y
  let obs := fun i=>(vs.map s.codec).getD i 0
  let p := SparseScalarTranscript.reversed m obs
  have e := interpret_first s pos m
  have t := (interpret_second s pos vs.reverse).trans
    (congrArg SparseForwardEuclid.init₁ (reversed_reads s m mp vs len))
  have short : p.natDegree < 2*m := SparseScalarTranscript.degree_reversed m mp obs
  refine ⟨?_,?_,?_⟩
  · change (SparseRecoveryEuclid.interpretRow s (SparseRecoveryEuclid.second vs.reverse)).rem.degree <
      (SparseRecoveryEuclid.interpretRow s (SparseRecoveryEuclid.first k m)).rem.degree
    rw [e,t]
    change p.degree < (X^(2*m):s.Scalar[X]).degree
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short)
  · have h : SparseRecoveryCodec.isZeroCode (oneCode k) ≠ true := by
      rw [Ne,zero_iff s,codec_one s pos]
      exact one_ne_zero
    change trim [oneCode k]=_
    simp [trim,degree?,h,y,SparseRecoveryEuclid.second]
  · obtain ⟨out,hit,_⟩ := SparseForwardEuclid.returns m p mp short
    have h := interpret_run s pos m (2*m) (SparseRecoveryEuclid.first k m) (SparseRecoveryEuclid.second vs.reverse)
    rw [e,t] at h
    unfold SparseForwardEuclid.search at hit
    rw [hit] at h
    cases z : run (seedWord s) m (2*m) x y with
    | none => rw [z] at h; contradiction
    | some u => exact ⟨u,rfl⟩

def main := test.seq search

def mainPrice (k m : ℕ) := testPrice k m (2*m)+1+searchPrice k (2*m+1) (2*m) (2*m)

include pos mp len in
theorem main_run :
    let x := SparseRecoveryEuclid.first k m
    let y := SparseRecoveryEuclid.second vs.reverse
    let w := 2*m+1
    ∃ a z, run (seedWord s) m (2*m) x y = some z ∧ trim z.den=z.den ∧
      fits w w a ∧ fits w w z ∧ main.Exec (bank (rows s m x y)) (bank (rows s m a z))
        (mainPrice k m) := by
  intro x y w
  obtain ⟨ord,ty,z,hit⟩ := initial_facts s pos m mp vs len
  obtain ⟨cost,ok⟩ := actual_frame s pos m mp vs len
  obtain ⟨hz,tz,a,ha,g⟩ := search_run s pos mp (show m≤2*m+1 by omega)
    (2*m) x y z ord ok ty hit
  refine ⟨a,z,hit,tz,ha,hz,?_⟩
  have h := test_run s m mp x y
  have l : y.rem.length=2*m := by simp [y,SparseRecoveryEuclid.second,len]
  rw [l] at h
  apply (h.seq g).mono
  unfold mainPrice searchPrice
  gcongr

end BitTape.Euclid
#print axioms BitTape.Euclid.main_run
