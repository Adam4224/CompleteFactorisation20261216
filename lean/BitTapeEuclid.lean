module

public import BitTapeEuclidMain
public import BitTapeEuclidMount

@[expose] public section

/-! End-to-end physical recovery. Only the literal field polynomial
and the 2m chronological words are supplied. All other tapes begin and
end blank except the normalized result. -/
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

open SparseRecoveryEuclid (recover normalize)
open BitSparseRecovery (scale_length)

def program := (initRows.seq main).seq last

def price (k m : ℕ) := 1000000*(m+1)^2*(k+1)^4

theorem priced (k m : ℕ) :
    Init.price k m+1+mainPrice k m+1+lastPrice k (2*m+1) ≤ price k m := by
  unfold Init.price mainPrice testPrice searchPrice unitPrice lastPrice price
  ring_nf
  omega

variable (s : Seed k) (pos : 0<k) (m : ℕ) (mp : 0<m)
variable (vs : PolyTape k) (len : vs.length=2*m)

include pos mp len in
theorem run :
    let f := seedWord s
    ∃ p, recover f m vs = some p ∧ p.length ≤ 2*m+1 ∧
      program.Exec (setup (literal f) (poly vs) []) (setup (literal f) [] (poly p)) (price k m) := by
  intro f
  have h := initRows_run s pos m mp vs len
  obtain ⟨a,z,hit,tz,fa,fz,g⟩ := main_run s pos m mp vs len
  have t := last_run s pos m (2*m+1) (by omega) a z fa fz tz
  refine ⟨normalize f z.den,?_,?_,((h.seq g).seq t).mono (priced _ _)⟩
  · rw [recover,hit]; rfl
  · exact (BitSparseRecovery.scale_length _ _ _).trans_le fz.2.2

include pos mp len in
theorem halts :
    let f := seedWord s
    ∃ p, recover f m vs = some p ∧ p.length ≤ 2*m+1 ∧
      program.Paid (setup (literal f) (poly vs) []) (setup (literal f) [] (poly p)) (2*price k m) := by
  obtain ⟨p,e,l,h⟩ := run s pos m mp vs len
  exact ⟨p,e,l,h.paid⟩

theorem finite : Finite (Stack ⊕ program.Aux) ∧ Finite (Control (Stack ⊕ program.Aux) Cell program.PC) :=
  program.finite

end BitTape.Euclid
#print axioms BitTape.Euclid.run
#print axioms BitTape.Euclid.halts
#print axioms BitTape.Euclid.finite
