module

public import BitYPublicTrial

@[expose] public section

namespace BitYPublic
open BitYCost BitXCode

def Forms {s m : ℕ} (forms : Fin s → FieldIncidences.Form (m+2)) (F : T) (K : ℕ) :=
  ∀ i : Fin s, ∃ a j, Call F (num i.val) a j ∧ Fields.RField (m+2) (forms i) a ∧
    j≤K ∧ (∀ l : Fin (m+2+1), Call a (num l.val) (integer (forms i l)) K)

def Bads {s : ℕ} (bad : Fin s → ℤ) (B : T) (K : ℕ) :=
  ∀ i : Fin s, Call B (num i.val) (integer (bad i)) K

end BitYPublic
