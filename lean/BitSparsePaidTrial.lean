module

public import BitSparsePaidRecover
public import BitSparsePaidCheck

@[expose] public section

/-! Astra 6.2. One packed trial from observation to a validated marked
dependency. A frame-width bound suffices for replay even when the sharper
degree bound on its output polynomial is available. -/
namespace BitSparsePaidTrial
open BitSparsePaidFold
open BitSparseCorePrice (Packed Vector)
open BitSparseCorePrice.Recovery (Tape Row decode decodeRow)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseSupportTranspose (Table)
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem return_length {w : ℕ} (s : Seed w) (wp : 0<w) (m : ℕ) (mp : 0<m)
    (reads p : Tape w) (len : reads.length=2*m)
    (found : BitSparseCorePrice.Recovery.recover (seedWord s) m reads=some p) :
    p.length≤2*m+1 := by
  let x := BitSparseCorePrice.Recovery.first w m
  let y := BitSparseCorePrice.Recovery.second reads.reverse
  let f := seedWord s
  change (BitSparseCorePrice.Recovery.run f m (2*m) x y).map _=some p at found
  cases eq : BitSparseCorePrice.Recovery.run f m (2*m) x y with
  | none => simp [eq] at found
  | some z =>
    simp only [eq,Option.map_some,Option.some.injEq] at found
    have inFrame := BitSparsePaidEuclid.returned_mem f m (2*m) x y z eq
    have r : decodeRow z∈BitSparseRecovery.reachedRows f m (2*m)
        (SparseRecoveryEuclid.first w m) (SparseRecoveryEuclid.second (decode reads).reverse) := by
      rw [←BitSparseCorePrice.Recovery.first_decode,←show decode reads.reverse=(decode reads).reverse from
        List.map_reverse,←BitSparseCorePrice.Recovery.second_decode,←BitSparseCorePrice.Recovery.reached_decode]
      exact List.mem_map.mpr ⟨_,inFrame,rfl⟩
    have actual := BitSparseRecovery.actual_frame s wp m mp (decode reads)
      (by simpa only [List.length_map] using len)
    have den := (actual.2 _ r).2.2
    have poly : BitSparseCorePrice.Recovery.normalize (seedWord s) z.den=p := found
    rw [←poly]
    simpa only [BitSparseCorePrice.Recovery.normalize,BitSparseCorePrice.Recovery.scale,
      List.length_map,decodeRow] using den

abbrev budget (m c S w : ℕ) :=
  (2*m)*BitSparsePaidKrylov.step m c S w+1+
    (8*m+6)*(100*BitSparsePaidDivision.frame (2*m+1) w)+
    2*(2*m+2)*BitSparsePaidPoly.unit w+
    (2*m+1)*BitSparsePaidKrylov.step m c S w+(m*(w+1)+4*m)+
    BitSparsePaidCheck.Budget m c S w+32*(w+1)

def trial {m c w : ℕ} (f : SparseBitPolynomial.Word) (valid : BitSparsePaidRecover.Good w f) (wp : 0<w)
    (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m))) (i : Fin m)
    (d : Vector m w) (e : Vector c w) (v u : Vector m w) :
    Paid (BitSparseCorePrice.trial f fw bw i d e v u).reply
      (budget m c (BitSparsePaidKrylov.edges fw bw) w) := by
  have hf : f.length≤w+1 := by obtain ⟨s,rfl⟩ := valid; simp [SparseBitField.seedWord]
  have mp := Nat.zero_lt_of_lt i.isLt
  let reads := BitSparsePaidKrylov.observe f hf fw bw d e u (2*m) v
  have len : reads.value.length=2*m := by
    rw [reads.agrees]
    have h := congrArg (fun q : List (SparseRecoveryCodec.Code w)×ℕ=>q.1.length)
      (BitSparseCorePrice.observe_decode f fw bw d e u (2*m) v)
    simp only [List.length_map] at h
    exact h.trans (BitSparseIndexed.observe_visits _ _ _ _ _ _ _ _).1
  let r := BitSparsePaidRecover.recover f valid wp m mp reads.value len
  have hr := r.fits
  have ho := reads.fits
  have unusedT := Nat.zero_le (2*(2*m+2)*BitSparsePaidPoly.unit w)
  have unusedR := Nat.zero_le ((2*m+1)*BitSparsePaidKrylov.step m c (BitSparsePaidKrylov.edges fw bw) w)
  have unusedV := Nat.zero_le (m*(w+1))
  match eq : r.value with
  | none =>
    refine ⟨none,reads.work+r.work+3,?_,?_⟩
    · simp only [BitSparseCorePrice.trial,←reads.agrees,←r.agrees,eq]
    · dsimp only [budget]; omega
  | some p =>
    have plen : p.length≤2*m+1 := by
      have hit := r.agrees.symm.trans eq
      obtain ⟨s,rfl⟩ := valid
      exact return_length s wp m mp _ p len hit
    by_cases shape : BitSparseCorePrice.Recovery.shape p
    · let trim := BitSparsePaidScan.trim p.tail
      have short : trim.value.length≤p.length := by
        rw [trim.agrees,BitSparseCorePrice.Recovery.trim]
        split <;> simp [List.length_take]
      let z := BitSparsePaidKrylov.replay f hf fw bw d e trim.value v
      let result := BitSparsePaidCheck.check bw i z.value
      refine ⟨result.value,reads.work+r.work+trim.work+z.work+result.work+20*(w+1),?_,?_⟩
      · simp only [result.agrees,z.agrees,trim.agrees,BitSparseCorePrice.trial,
          ←reads.agrees,←r.agrees,eq,if_pos shape]
      · have ht := trim.fits
        have cap : 2*(p.tail.length+1)*BitSparsePaidPoly.unit w≤2*(2*m+2)*BitSparsePaidPoly.unit w :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
            have : p.tail.length≤p.length := by cases p <;> simp
            omega))
        have hz := z.fits
        have inc := Nat.mul_le_mul_right (BitSparsePaidKrylov.step m c (BitSparsePaidKrylov.edges fw bw) w)
          (short.trans plen)
        have hc := result.fits
        have edges : (SparseSequentialProducts.edges bw.get).length≤BitSparsePaidKrylov.edges fw bw := by
          dsimp only [BitSparsePaidKrylov.edges]; omega
        have chk : BitSparsePaidCheck.Budget m c (SparseSequentialProducts.edges bw.get).length w≤
            BitSparsePaidCheck.Budget m c (BitSparsePaidKrylov.edges fw bw) w := by
          dsimp only [BitSparsePaidCheck.Budget]; gcongr
        dsimp only [budget]; omega
    · refine ⟨none,reads.work+r.work+20*(w+1),?_,?_⟩
      · simp only [BitSparseCorePrice.trial,←reads.agrees,←r.agrees,eq,if_neg shape]
      · dsimp only [budget]; omega

end BitSparsePaidTrial
set_option linter.hashCommand false in
#print axioms BitSparsePaidTrial.trial
