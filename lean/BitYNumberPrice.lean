module

public import BitYNumberProgram
public import BitYBackendRate

@[expose] public section

noncomputable section
namespace BitYNumber
open BitXCode BitYFeasible BitYSeed BitYCost BitYSource
open BitYBackend (Rate Cost)
open BitPrivateNumberSchedule (schedule)
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

theorem top_mono {m M : ℕ} {u : BitPrivateTopInput.Params} (h : TopWidth u m)
    (l : m ≤ M) : TopWidth u M :=
  ⟨h.fieldSize.trans l,h.width.trans l,h.rational.trans l,h.base.trans l,h.target.trans l,
    h.raw.trans l,h.algebraic.trans l,h.candidates.trans l⟩
theorem frame_mono {m M : ℕ} {u : BitPrivateInternalInput.Params} (h : FrameWidth u m)
    (l : m ≤ M) : FrameWidth u M :=
  ⟨h.fieldSize.trans l,h.width.trans l,h.rational.trans l,h.lower.trans l,h.upper.trans l,h.cut.trans l,
    h.raw.trans l,h.algebraic.trans l,h.candidates.trans l⟩

def coeff (k N d : ℕ) := (unit k N+(N.size.size+5)+2)^d
def price (k N : ℕ) := coeff k N (exp topData.fast)+coeff k N (exp entry_fast)+
  coeff k N (Classical.choose topData.size)+coeff k N (Classical.choose frameData.size)+
  coeff k N (Classical.choose bitsData.small)+100

theorem small_fee {X : ℕ → Type} (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => price k N) ∧ Rate (X:=X) 0 (fun N _ => openFee k N) := by
  have c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have u := ((c k).add (c (2^k))).add b
  have co := fun d => ((u.add (b.size.add (c 5))).add (c 2)).pow d
  exact ⟨(((((co _).add (co _)).add (co _)).add (co _)).add (co _)).add (c 100),
    ((c 2).left ((u.add (c 2)).pow _)).add (c 100)⟩

theorem below {N k j : ℕ} (hj : j ≤ N.size.size+5) (d : ℕ) :
    (unit k N+j+2)^d ≤ coeff k N d := Nat.pow_le_pow_left (by omega) _

theorem tables {k N M : ℕ} (limit : price k N ≤ M) :
    Tables N (BitPrivateNumberSchedule.top k N) (schedule k N) (topTree k N) (schedTree k N) M := by
  unfold price at limit
  have hi (i : Fin 5) : i.val ≤ N.size.size+5 := by omega
  have tag (j : ℕ) (le : j≤N.size.size+5) : (entry ⟨k,N,j⟩).bits ≤ M := by
    refine (Classical.choose_spec bitsData.small ⟨k,N,j⟩).trans ((below (k:=k) le _).trans ?_)
    omega
  refine ⟨?_,sched_repr _ _,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨_,(top_call k N i).mono ?_,Top_repr (trow ⟨k,N,i⟩)⟩
    have := below (k:=k) (hi i) (exp topData.fast)
    unfold topPrice
    omega
  · intro j hj
    refine ⟨_,(level_call k N j).mono ?_,at_repr ⟨k,N,j⟩⟩
    have := below (k:=k) hj (exp entry_fast)
    unfold levelPrice
    omega
  · intro i
    exact top_mono (Classical.choose_spec topData.size ⟨k,N,i⟩)
      ((below (k:=k) (hi i) _).trans (by omega))
  · exact (frame_mono (Classical.choose_spec frameData.size ⟨k,N,0⟩)
      ((below (k:=k) (N:=N) (Nat.zero_le _) _).trans (show _ ≤ M by omega))).lower
  · exact tag 1 (by omega)
  · intro j hj
    exact ⟨tag j hj,frame_mono (Classical.choose_spec frameData.size ⟨k,N,j⟩)
      ((below (k:=k) hj _).trans (by omega))⟩
end BitYNumber
#print axioms BitYNumber.tables
#print axioms BitYNumber.small_fee
