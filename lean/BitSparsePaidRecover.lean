module

public import BitSparsePaidEuclid

@[expose] public section

/-! Astra 6.2. Pay for one full Euclidean recovery, including failed
recovery, normalization, all positive quotient shifts and setup. -/
namespace BitSparsePaidRecover
open BitSparsePaidFold
open BitSparsePaidDivision (frame fit)
open BitSparsePaidUpdate (Fits)
open BitSparseCorePrice.Recovery (Tape Row steps natDegree reached shiftLog first second decodeRow decode)
open SparseBitPolynomial (Word)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
set_option autoImplicit false
set_option maxHeartbeats 3500000

def norm {w W : ℕ} (f : Word) (wp : 0<w) (hf : f.length≤w+1)
    (a : Tape w) (ha : a.length≤W) :
    Paid (BitSparseCorePrice.Recovery.normalize f a) (8*frame W w) := by
  let d := BitSparsePaidScan.degree a
  let lead := BitSparsePaidScan.get (d.value.getD 0) a (BitSparseCorePrice.pack 0)
  let inverse := inv f wp hf lead.value
  let scaled := BitSparsePaidPoly.scale f hf inverse.value a
  refine ⟨scaled.value,d.work+lead.work+inverse.work+scaled.work+w+6,?_,?_⟩
  · rw [scaled.agrees,inverse.agrees,lead.agrees,d.agrees]; rfl
  · have h1 := d.fits.trans (fit w ha)
    have h2 := lead.fits
    have scan := BitSparsePaidDivision.scan w ha
    have h3 := inverse.fits
    have hu := BitSparsePaidPoly.basic w
    have hu' : BitSparsePaidPoly.unit w≤frame W w := by simpa using (fit w (Nat.zero_le W))
    have h4 := scaled.fits.trans (fit w ha)
    omega

abbrev Good (w : ℕ) (f : Word) := ∃s : Seed w,f=seedWord s

def recover {w : ℕ} (f : Word) (valid : Good w f) (wp : 0<w) (m : ℕ) (mp : 0<m)
    (reads : Tape w) (len : reads.length=2*m) :
    Paid (BitSparseCorePrice.Recovery.recover f m reads)
      ((8*m+6)*(100*frame (2*m+1) w)) := by
  let W := 2*m+1
  let x := first w m
  let y := second reads.reverse
  have readable : (decode reads).length=2*m := by simpa only [List.length_map] using len
  have fx : decodeRow x=SparseRecoveryEuclid.first w m := BitSparseCorePrice.Recovery.first_decode w m
  have fy : decodeRow y=SparseRecoveryEuclid.second (decode reads).reverse := by
    exact (BitSparseCorePrice.Recovery.second_decode reads.reverse).trans
      (congrArg SparseRecoveryEuclid.second List.map_reverse)
  have good (z : Row w) (hz : z∈reached f m (2*m) x y) : Fits W z := by
    have inside : decodeRow z∈BitSparseRecovery.reachedRows f m (2*m)
        (SparseRecoveryEuclid.first w m) (SparseRecoveryEuclid.second (decode reads).reverse) := by
      rw [←fx,←fy,←BitSparseCorePrice.Recovery.reached_decode]
      exact List.mem_map.mpr ⟨z,hz,rfl⟩
    obtain ⟨s,rfl⟩ := valid
    have actual := BitSparseRecovery.actual_frame s wp m mp (decode reads) readable
    simpa only [BitSparseRecovery.fits,decodeRow,List.length_map] using actual.2 _ inside
  have shifts : (shiftLog f m (2*m) x y).sum≤2*m := by
    rw [BitSparseCorePrice.Recovery.shiftLog_decode,fx,fy]
    obtain ⟨s,rfl⟩ := valid
    exact (BitSparseRecovery.actual_frame s wp m mp (decode reads) readable).1
  have hf : f.length≤w+1 := by obtain ⟨s,rfl⟩ := valid; simp [SparseBitField.seedWord]
  let r := BitSparsePaidEuclid.run f wp hf m (2*m) x y good
  have hr := r.fits
  have inc := Nat.mul_le_mul_right (80*frame W w)
    (Nat.add_le_add_right shifts (3*(2*m+1)))
  have setup := BitSparsePaidDivision.scan w (Nat.le_refl W)
  match eq : r.value with
  | none =>
    refine ⟨none,r.work+8*(W+w+1),?_,?_⟩
    · change none=(BitSparseCorePrice.Recovery.run f m (2*m) x y).map _
      rw [←r.agrees,eq]; rfl
    · change _≤(8*m+6)*(100*frame W w)
      have hu := (BitSparsePaidPoly.basic w).1
      have hu' : BitSparsePaidPoly.unit w≤frame W w := by simpa using (fit w (Nat.zero_le W))
      nlinarith only [hr,inc,setup,hu,hu',Nat.zero_le (m*frame W w),Nat.zero_le w]
  | some z =>
    have reachedZ := BitSparsePaidEuclid.returned_mem f m (2*m) x y z (r.agrees.symm.trans eq)
    let p := norm f wp hf z.den (good z reachedZ).2.2
    refine ⟨some p.value,r.work+p.work+8*(W+w+1),?_,?_⟩
    · change some p.value=(BitSparseCorePrice.Recovery.run f m (2*m) x y).map _
      rw [←r.agrees,eq,p.agrees]; rfl
    · change _≤(8*m+6)*(100*frame W w)
      have hu := (BitSparsePaidPoly.basic w).1
      have hu' : BitSparsePaidPoly.unit w≤frame W w := by simpa using (fit w (Nat.zero_le W))
      nlinarith only [hr,inc,setup,hu,hu',p.fits,Nat.zero_le (m*frame W w),Nat.zero_le w]

end BitSparsePaidRecover
set_option linter.hashCommand false in
#print axioms BitSparsePaidRecover.recover
