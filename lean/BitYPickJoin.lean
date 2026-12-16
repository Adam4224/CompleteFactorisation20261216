module

public import BitYPickRate

@[expose] public section

/-! The table construction must include its selector price. After that
only the post-CRT filter and the slot and reconstruction costs remain. -/
namespace BitYLast.Private
open BitYBackend (Rate Cost)
open BitYResume (Request)
open BitYCarried (Prep Finish)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open Filter
noncomputable section
variable {k N : ℕ}

def TableFilter (_q : Request k N) (A K D : ℕ) :=
  Prep N (drawLimits N (raw k N)) (BitYPick.bounded N K) A ∧ Finish N D

def TableCosts (k : ℕ) :=
  ∃ f g h : Cost (Request k), Rate 0 f ∧ Rate 0 g ∧ Rate 0 h ∧
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, TableFilter q (f N q) (g N q) (h N q)

theorem selection (h : TableCosts k) : LocalCosts k := by
  obtain ⟨f,g,p,a,b,c,paid⟩ := h
  refine ⟨f,_,p,a,BitYPick.price_rate k b,c,?_⟩
  filter_upwards [paid] with n r
  exact fun q => ⟨_,(r q).1,BitYPick.paid _ _ _,(r q).2⟩
end
end BitYLast.Private
#print axioms BitYLast.Private.selection
