module

public import BitYSparseNormalize

@[expose] public section

/-! Start the Euclidean loop at the actual pair of rows and extract
the two branches of the recovery receipt. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
variable {a b : Tape w} {W : ℕ}
variable {z' : Packed w}
open BitSparsePaidDivision (shift eliminate loop)
open BitSparsePaidScan (take)
open BitSparsePaidQuotient (divide)
open BitSparsePaidFold (inv)
open BitSparsePaidCofactor (cofactor)
open BitSparsePaidUpdate (update Fits)
open BitSparseCorePrice.Recovery (Row)
variable {u v : Row w}
open BitSparsePaidEuclid (run first_mem second_mem)
open BitSparseCorePrice.Recovery (reached natDegree)
open BitSparsePaidRecover (norm recover Good)
open BitSparseCorePrice.Recovery (first second)

open BitSparseCorePrice.Recovery (decode decodeRow)

theorem recover_frames (valid : Good w f) (wp : 0<w) (mp : 0<m) (len : a.length=2*m) :
    Frames (2*m+1) f m (2*m) (first w m) (second a.reverse) := by
  have readable : (decode a).length=2*m := by simpa only [List.length_map] using len
  have fx := BitSparseCorePrice.Recovery.first_decode w m
  have fy : decodeRow (second a.reverse)=SparseRecoveryEuclid.second (decode a).reverse :=
    (BitSparseCorePrice.Recovery.second_decode a.reverse).trans
      (congrArg SparseRecoveryEuclid.second List.map_reverse)
  intro z hz
  have inside : decodeRow z∈BitSparseRecovery.reachedRows f m (2*m)
      (SparseRecoveryEuclid.first w m) (SparseRecoveryEuclid.second (decode a).reverse) := by
    rw [←fx,←fy,←BitSparseCorePrice.Recovery.reached_decode]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨s,rfl⟩ := valid
  have actual := BitSparseRecovery.actual_frame s wp m mp (decode a) readable
  simpa only [BitSparseRecovery.fits,decodeRow,List.length_map] using actual.2 _ inside

theorem good_length (valid : Good w f) : f.length≤w+1 := by
  obtain ⟨s,rfl⟩ := valid
  simp [SparseBitField.seedWord]

def recoveryLoop (valid : Good w f) (wp : 0<w) (mp : 0<m) (len : a.length=2*m) :=
  run f wp (good_length valid) m (2*m) (first w m) (second a.reverse)
    (recover_frames valid wp mp len)

theorem norm_length (valid : Good w f) (wp : 0<w) (mp : 0<m) (len : a.length=2*m)
    (eq : (recoveryLoop valid wp mp len).value=some u) : u.den.length≤2*m+1 := by
  have hit := (recoveryLoop valid wp mp len).agrees.symm.trans eq
  have mem := BitSparsePaidEuclid.returned_mem f m (2*m) (first w m) (second a.reverse) u hit
  exact (recover_frames valid wp mp len u mem).2.2

theorem recovery_none (valid : Good w f) (wp : 0<w) (mp : 0<m) (len : a.length=2*m)
    (eq : (recoveryLoop valid wp mp len).value=none) :
    (recover f valid wp m mp a len).value=none ∧
    (recover f valid wp m mp a len).work=(recoveryLoop valid wp mp len).work+8*(2*m+1+w+1) := by
  unfold recover
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · rename_i e
    cases eq.symm.trans e

theorem recovery_some (valid : Good w f) (wp : 0<w) (mp : 0<m) (len : a.length=2*m)
    (eq : (recoveryLoop valid wp mp len).value=some u) :
    let p := norm f wp (good_length valid) u.den (norm_length valid wp mp len eq)
    (recover f valid wp m mp a len).value=some p.value ∧
    (recover f valid wp m mp a len).work=(recoveryLoop valid wp mp len).work+p.work+
      8*(2*m+1+w+1) := by
  unfold recover
  dsimp only
  split
  · rename_i e
    cases eq.symm.trans e
  · rename_i e
    have same := Option.some.inj (eq.symm.trans e)
    subst u
    exact ⟨rfl,rfl⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.recovery_some
