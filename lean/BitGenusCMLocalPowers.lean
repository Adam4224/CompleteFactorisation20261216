module

public import BitGenusCMInterpolation

@[expose] public section

/-! Use one pair of local parameters at each evaluation point and fill the remaining degree with a unit. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


abbrev Multi (p : ℕ) := Fin p × Fin p

def order {p : ℕ} (i : Multi p) := i.1.val + i.2.val
def word {p : ℕ} (i : Multi p) :=
  List.replicate i.1.val false ++ List.replicate i.2.val true

structure Patch (N : L.Normalized O) (x : Q L) where
  A : Ladder N
  unit : A.P x ≠ 0
  X : Fn L O
  Y : Fn L O
  gx : L.Grade O 32 X
  gy : L.Grade O 32 Y
  zx : X x = 0
  zy : Y x = 0
  dx : ∀ t, A.step t 32 X x ≠ 0 ↔ t = false
  dy : ∀ t, A.step t 32 Y x ≠ 0 ↔ t = true

namespace Patch
variable {p : ℕ} {x : Q L} (C : Patch N x)

def fill (m : ℕ) (i : Multi p) := m/2 - 16 * order i

def term (m : ℕ) (i : Multi p) := C.X^i.1.val * C.Y^i.2.val * C.A.P ^ fill m i

theorem weight_eq (hm : Even m) (big : 64*p ≤ m) (i : Multi p) :
    Ladder.cost 32 (2*fill m i) i.1.val i.2.val = m := by
  unfold Ladder.cost fill order
  obtain ⟨k,hk⟩ := hm
  omega

theorem grade (hm : Even m) (big : 64*p ≤ m) (i : Multi p) :
    L.Grade O m (C.term m i) := by
  have h := ((C.gx.pow i.1.val).mul (C.gy.pow i.2.val)).mul (C.A.grade.pow (fill m i))
  change L.Grade O (Ladder.cost 32 (2*fill m i) i.1.val i.2.val) (C.term m i) at h
  rwa [weight_eq hm big i] at h

theorem detect [CharP (κ O) p] (hm : Even m) (big : 64*p ≤ m) {i j : Multi p}
    (le : order i ≤ order j) : C.A.test x (word i) m (C.term m j) ≠ 0 ↔ i = j := by
  have h := C.A.hit x C.gx C.gy C.zx C.zy C.dx C.dy (word i)
    (C.A.grade.pow (fill m j)) j.1.isLt j.2.isLt (by simpa [word,order] using le)
  rw [weight_eq hm big j,Pi.pow_apply] at h
  exact h.trans (by simp [word,List.count_replicate,C.unit,Prod.ext_iff,Fin.ext_iff])
end Patch

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Patch.detect
