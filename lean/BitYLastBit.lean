module

public import BitYLastLists

@[expose] public section

/-! Exact charged filter on a returned binary dependency. The
label is a pointer. Only the binary coefficient is inspected. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPre (mod_apply eq_apply)

noncomputable def pick := ((((zmodEqCode.app (num 2).literal).app (T.arg.snd.lam.app (T.arg.snd.lam.app (index 0)))).app
    ((zmodNatCastBody T.arg (num 1).literal).lam.app (num 2).literal)).branch T.nil.literal
    ((T.arg.mk T.nil.literal).lam.app (T.arg.fst.lam.app (index 0))))

def choose {α : Type} (p : α × (ℕ×ZMod 2)) := if p.2.2=1 then some p.1 else none

theorem picked {α : Type} (R : Rel α) (ρ : T) :
    Select (RP R (RP RN (RZ 2))) R choose (.pair pick ρ) 1500 := by
  rintro ⟨a,i,b⟩ _ ⟨x,_,rfl,hx,y,z,rfl,_,hz⟩
  have split : b=0 ∨ b=1 := (by decide : ∀ b : ZMod 2, b=0 ∨ b=1) b
  rcases split with rfl|rfl
  · change z = num 0 at hz
    subst z
    have h := within_eval% pick at (push (.pair x (.pair y (num 0))) pick ρ)
      using [mod_apply (m:=1) (n:=2),eq_apply (m:=0) (n:=1)]
    exact ⟨_,Call.body (h.mono (by decide)),by simp [choose,RO]⟩
  · change z = num 1 at hz
    subst z
    have h := within_eval% pick at (push (.pair x (.pair y (num 1))) pick ρ)
      using [mod_apply (m:=1) (n:=2),eq_apply (m:=1) (n:=1)]
    exact ⟨_,Call.body (h.mono (by decide)),by simp only [choose,ite_true]; exact ⟨_,rfl,hx⟩⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.picked
