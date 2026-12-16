module

public import BitTapeDegreeSend

@[expose] public section

namespace BitTape.Degree
open SparseRecoveryCodec (Code PolyTape isZeroCode)
open SparseRecoveryEuclid (trim)
open BitTape.Field (word poly)
open Sparse (encode)
set_option maxHeartbeats 2700000
set_option maxRecDepth 9000
variable {k : ℕ}

def tally (n : ℕ) : L := List.replicate n .mark

theorem fetch_all (a : PolyTape k) (s : L) :
    Run .fetch (bank s [] [] [] (poly a).reverse) done
      (setup (poly a ++ s) (tally (trim a).length) (poly (trim a)) (peak a))
      (6*(poly a).length+3*a.length+1) := by
  induction a using List.reverseRecOn generalizing s with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | append_singleton a x ih =>
    have e : poly (a++[x]) = poly a ++ word x := by simp [poly]
    rw [e,List.reverse_append,List.append_assoc,trim_snoc]
    have h := fetch x a s
    cases z : isZeroCode x with
    | true =>
      have eq : peak (a++[x]) = peak a := by simp only [peak,trim_snoc,z,ite_true]
      simp only [eq,ite_true]
      rw [z] at h
      apply ((h.trans (drop _ _ _)).trans (ih (word x ++ s))).mono
      simp only [List.length_append,Field.word_length,List.length_singleton]
      omega
    | false =>
      rw [z] at h
      have back : Run .rewind (bank (word x ++ s) [] [] (word x) (poly a).reverse)
          .send (bank s [] [] (word x) (poly (a++[x])).reverse) (k+1) := by
        rw [e]
        simpa [word,ScaleRun.maskRow] using rewind (encode x) s (word x) (poly a).reverse
      have u := (h.trans back).trans (send (a++[x]) s [] [] (word x))
      simp only [List.append_nil,e,List.append_assoc] at u
      simp only [Bool.false_eq_true,ite_false,peak_snoc a x z,e]
      apply u.mono
      simp only [List.length_append,Field.word_length,List.length_singleton]
      omega

theorem run (a : PolyTape k) :
    Runs rule start (setup (poly a) [] [] []) done
      (setup (poly a) (tally (trim a).length) (poly (trim a)) (peak a)) (price k a.length) := by
  have h := reverse (poly a) []
  have t := fetch_all a []
  simp only [List.append_nil] at h t
  apply (h.trans t).mono
  rw [Field.poly_length,price]
  ring_nf
  omega

theorem halts (a : PolyTape k) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (setup (poly a) [] [] []) p)
      (enter done (setup (poly a) (tally (trim a).length) (poly (trim a)) (peak a)) p)
      (2*price k a.length) :=
  (run a).halts stopped p r

end BitTape.Degree
#print axioms BitTape.Degree.halts
