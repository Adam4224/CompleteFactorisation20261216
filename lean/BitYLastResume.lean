module

public import BitYLastDecision

@[expose] public section

/-! Read the public backend result. Only a returned row uses
the absolute-index lookup, sort, and scalar continuation. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (Response RPivots)
open BitYBackend (Rate Cost Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)

variable {k N : ℕ}

open BitYPre (add_apply mul_apply)
open BitYSetup (get)
open LiteralSelectedRows (absolute)


noncomputable def afterRows := remaining.right.left.right
noncomputable def afterCount := afterRows.right.left.right
noncomputable def rootBody := T.app scalar.lam absCall

noncomputable def node (p : T) (n a b : ℕ) (ρ : T) :=
  push (num a) decision (push (num n) afterCount (push (.pair p (num b)) afterRows ρ))

theorem ended (j : ℕ) (u : T) (n a b : ℕ) (ρ : T) (lt : j=0 ∨ j=2) :
    ∃ v, Within decision (node (.pair (.tag j) u) n a b ρ) v (tickFee a b + tickFee a b) := by
  rcases lt with rfl|rfl
  · obtain ⟨_,h⟩ := stop (r:=rootBody) u a b
      (.pair decision (.pair (num n) (.pair afterCount (.pair afterRows ρ))))
    exact ⟨_,h.mono (Nat.le_add_right _ _)⟩
  · have c := within_eval% (decideRow rootBody) at (node (.pair (.tag 2) u) n a b ρ)
      using [add_apply (m:=a) (n:=b), add_apply]
    exact ⟨_,c.mono (by unfold tickFee; omega)⟩

theorem resume {u v ρ : T} {i a b n : ℕ}
    (h : Within rootBody (push u.left rootBody (node (.pair (.tag 1) u) n a b ρ)) v i) :
    Within decision (node (.pair (.tag 1) u) n a b ρ) v (i+tickFee a b) := by
  have c := within_eval% (decideRow rootBody) at (node (.pair (.tag 1) u) n a b ρ)
    using [add_apply (m:=a) (n:=b),h]
  exact c.mono (by unfold tickFee; omega)

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.resume
