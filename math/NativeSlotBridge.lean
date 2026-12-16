module

public import NativeMixedDraws
public import PhysicalPivotCoverage

@[expose] public section

/-! Astra 6.2. The auxiliary sampler and mixed-field archive use exactly the
same numbered field tuple, with the same binary seed and sampled tape. -/
noncomputable section
namespace NativeActualMixedArchive.AuxDraw

open Polynomial PhysicalPivotCoverage
open scoped Classical NumberField
variable {N n k : ℕ} {f₂ : Polynomial (ZMod 2)}

def fromSlot (s : Slot N n f₂) (h : s.admitted)
    (monic : f₂.Monic) (irr : Irreducible f₂) (degree : f₂.natDegree = n+2) : AuxDraw N n where
  binary := f₂
  monic := monic
  irreducible := irr
  degree := degree
  centered := s.base
  Q := s.Q
  r := s.r
  primeDraw := h.1
  offsetDraw := h.2.1
  tape := s.xs
  bad := s.bad

@[simp] theorem fromSlot_data (s : Slot N n f₂) (h : s.admitted)
    (monic : f₂.Monic) (irr : Irreducible f₂) (degree : f₂.natDegree = n+2) :
    (fromSlot s h monic irr degree).data = s.data := rfl

@[simp] theorem fromSlot_denominator (s : Slot N n f₂) (h : s.admitted)
    (monic : f₂.Monic) (irr : Irreducible f₂) (degree : f₂.natDegree = n+2) :
    IsUnit ((fromSlot s h monic irr degree).proposal.Q : ZMod N) := h.2.2.1

theorem fromSlot_bad (s : Slot N n f₂) (h : s.admitted)
    (monic : f₂.Monic) (irr : Irreducible f₂) (degree : f₂.natDegree = n+2) :
    (fromSlot s h monic irr degree).proposal.A ∣ (fromSlot s h monic irr degree).bad := by
  obtain ⟨_,_,_,_,_,_,claimed⟩ := h
  exact claimed

def fromSlots (slots : Fin k → Slot N n f₂) (h : ∀ f, (slots f).admitted)
    (monic : f₂.Monic) (irr : Irreducible f₂) (degree : f₂.natDegree = n+2) : Fin k → AuxDraw N n :=
  fun f => fromSlot (slots f) (h f) monic irr degree

theorem fromSlots_data (slots : Fin k → Slot N n f₂) (h : ∀ f, (slots f).admitted)
    (monic : f₂.Monic) (irr : Irreducible f₂) (degree : f₂.natDegree = n+2) :
    (fun f => (fromSlots slots h monic irr degree f).data) = fun f => (slots f).data := rfl

end NativeActualMixedArchive.AuxDraw
