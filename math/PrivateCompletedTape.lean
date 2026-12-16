module

public import LateNumericPrivateDriver
public import KalaiPhysicalPrivateRow

@[expose] public section

/-! Astra 6.2. Sequential consumption of the actual accepted
pairs from the class sampler. The unread suffix is arbitrary. -/
namespace PrivateCompletedTape
open PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation KalaiAcceptedIdeal
open scoped Classical BigOperators

def read : List PairCode → Option PairCode × List PairCode
  | [] => (none,[])
  | p::ps => (some p,ps)

theorem at_prefix {n : ℕ} (seq : Fin n → PairCode) (tail : List PairCode) (i : Fin n) :
    tapeAt read i.val (List.ofFn seq ++ tail)=some (seq i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ,List.cons_append]
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact ih (fun j=>seq j.succ) j

variable {u v n : ℕ} [Fact (2<u)] [Fact (2<v)]

def pack (I : Accepted (orderDisc u v)) (T : Fin n → Accepted (orderDisc u v))
    (tail : List PairCode) : List PairCode :=
  PairCode.ofAccepted I :: (List.ofFn (fun i=>PairCode.ofAccepted (T i)) ++ tail)

theorem physical (I : Accepted (orderDisc u v)) (T : Fin n → Accepted (orderDisc u v))
    (tail : List PairCode) :
    (read (pack I T tail)).1=some (PairCode.ofAccepted (canonPair I.classOf)) ∧
      ∀ i : Fin n, tapeAt read i.val (read (pack I T tail)).2=
        some (PairCode.ofAccepted (canonPair (T i).classOf)) := by
  constructor
  · rw [canonPair_unique]; rfl
  · intro i
    rw [canonPair_unique]
    exact at_prefix (fun j=>PairCode.ofAccepted (T j)) tail i

theorem codes (I : Classes u v) (T : Fin n → Classes u v) (tail : List PairCode) :
    (read (pack (canonPair I) (canonPair ∘ T) tail)).1=some (PairCode.ofAccepted (canonPair I)) ∧
      ∀ i : Fin n,tapeAt read i.val (read (pack (canonPair I) (canonPair ∘ T) tail)).2=
        some (PairCode.ofAccepted (canonPair (T i))) := by
  exact ⟨rfl,at_prefix (fun j=>PairCode.ofAccepted (canonPair (T j))) tail⟩

noncomputable def codeAt (t : Fin (n+1) → Classes u v) (tail : List PairCode) :=
  pack (canonPair (t 0)) (fun i=>canonPair (t i.succ)) tail

/-- The executable may stop after an adaptive prefix. Summing any
event of the actual stream over the physical accepted-class law
is exactly uniform counting on the completed class arrays. -/
theorem event {k : ℕ} (room : KalaiClassLaw.cap (u*v) ≤ 2^k) (tail : List PairCode)
    (P : List PairCode → Prop) :
    KalaiPhysicalPrivateRow.physicalEventMass room (fun t : Fin (n+1) → Classes u v=> P (codeAt t tail)) =
      (∑ t : Fin (n+1) → Classes u v, if P (codeAt t tail) then
        1/(Fintype.card (Fin (n+1) → Classes u v):ℝ) else 0) := by
  classical
  unfold KalaiPhysicalPrivateRow.physicalEventMass
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro t _
  by_cases h : P (codeAt t tail) <;> simp [h,KalaiPhysicalPrivateRow.physical_array_uniform]

end PrivateCompletedTape
set_option linter.hashCommand false in
#print axioms PrivateCompletedTape.physical
set_option linter.hashCommand false in
#print axioms PrivateCompletedTape.event
