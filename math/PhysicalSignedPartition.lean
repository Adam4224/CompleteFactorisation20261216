module

public import PhysicalPairResidual

@[expose] public section

/-! Astra 6.2. The actual four reflected quadrants partition the retained
plane; a scalar residual indexed by its unsigned radial cell is consistent
across different partners and opposite signs. -/
noncomputable section
namespace PhysicalSignedPartition
open Finset PhysicalGeometricCells CoefficientCellLaw PhysicalCellCover PhysicalPairResidual
open scoped Classical

structure Grid (m : ℕ) where
  X : ℝ
  r : ℝ
  J : ℕ
  xp : 0≤X
  rp : 0<r
  wide : ∀i : Fin J,2*m≤length X r i.val

abbrev Slot {m : ℕ} (G : Grid m) := Fin G.J×Bool
def sign (b : Bool) : ℤ := if b then 1 else -1
theorem involution (b : Bool) : sign b*sign b=1 := by cases b <;> decide

def chart {m : ℕ} (G : Grid m) (i : Slot G) : Interval m :=
  ⟨node G.X G.r (i.1.val+1)+1,length G.X G.r i.1.val,G.wide i.1,sign i.2,involution i.2⟩

theorem charIff {m : ℕ} (G : Grid m) (i : Slot G) (z : ℤ) : member (chart G i) z ↔
    z.natAbs∈block G.X G.r i.1.val ∧ (if i.2 then 0<z else z<0) := by
  have bounds := reflection (X:=G.X) (r:=G.r) i.1.val m (sign i.2) (involution i.2) (G.wide i.1) z
  dsimp only at bounds
  rw [chart,bounds]
  have lo : (0:ℤ)≤(node G.X G.r (i.1.val+1):ℤ) := Int.natCast_nonneg _
  rcases i with ⟨i,b⟩
  clear bounds
  cases b <;> cases z <;> simp [sign,block,Int.negSucc_eq] at * <;> omega

theorem unique {m : ℕ} (G : Grid m) {i j : Slot G} {z : ℤ} (hi : member (chart G i) z)
    (hj : member (chart G j) z) : i=j := by
  have a := (charIff G i z).mp hi
  have b := (charIff G j z).mp hj
  have ix : i.1.val=j.1.val := by
    by_contra no
    exact Finset.disjoint_left.mp (PhysicalGeometricCells.disjoint G.xp G.rp no) a.1 b.1
  apply Prod.ext (Fin.ext ix)
  have bit (s t : Bool) (hs : if s then 0<z else z<0) (ht : if t then 0<z else z<0) : s=t := by
    cases s <;> cases t
    · rfl
    · exact False.elim (lt_asymm (show z<0 from hs) (show 0<z from ht))
    · exact False.elim (lt_asymm (show 0<z from hs) (show z<0 from ht))
    · rfl
  exact bit i.2 j.2 a.2 b.2

theorem radial {m : ℕ} (G : Grid m) (z : ℤ) (low : node G.X G.r G.J<z.natAbs)
    (hi : z.natAbs≤node G.X G.r 0) : ∃i : Slot G,member (chart G i) z := by
  obtain ⟨i,ix,loc⟩ := (covers G.xp G.rp G.J z.natAbs).mpr ⟨low,hi⟩
  by_cases s : 0<z
  · exact ⟨(⟨i,ix⟩,true),(charIff _ _ _).mpr ⟨loc,by simpa using s⟩⟩
  · have neg : z<0 := by
      have nz := Nat.ne_of_gt ((Nat.zero_le _).trans_lt low)
      omega
    exact ⟨(⟨i,ix⟩,false),(charIff _ _ _).mpr ⟨loc,by simpa using neg⟩⟩

theorem retainedCover {m : ℕ} (G : Grid m) (ax : GaussianMarginals.Axis) (R L : ℝ)
    (lo : (node G.X G.r G.J:ℝ)≤L) (hi : |ax.center|+R*ax.width≤G.X) (z : ℤ) (keep : retained ax R L z) :
    ∃i : Slot G,member (chart G i) z := by
  have repr : ((z.natAbs:ℕ):ℝ)=|(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have low : (node G.X G.r G.J:ℝ)<(z.natAbs:ℝ) := repr ▸ lo.trans_lt keep.1
  have norm := abs_sub_le (z:ℝ) ax.center 0
  simp only [sub_zero] at norm
  have high : (z.natAbs:ℝ)≤G.X := repr ▸ (by linarith only [norm,keep.2,hi] : |(z:ℝ)|≤G.X)
  have h' : z.natAbs≤⌊G.X⌋₊ := Nat.le_floor high
  exact radial G _ (Nat.cast_lt.mp low) (by simpa [node,level] using h')

theorem plane {m n : ℕ} (G : Grid m) (H : Grid n) (ax ay : GaussianMarginals.Axis) (R L₁ L₂ : ℝ)
    (xl : (node G.X G.r G.J:ℝ)≤L₁) (xu : |ax.center|+R*ax.width≤G.X)
    (yl : (node H.X H.r H.J:ℝ)≤L₂) (yu : |ay.center|+R*ay.width≤H.X) :
    (∀i j : Slot G×Slot H,i≠j → ∀z z' : ℤ,member (chart G i.1) z → member (chart H i.2) z' →
      member (chart G j.1) z → member (chart H j.2) z' → False) ∧
    (∀z z' : ℤ,retained ax R L₁ z → retained ay R L₂ z' →
      ∃i : Slot G×Slot H,member (chart G i.1) z ∧ member (chart H i.2) z') := by
  refine ⟨fun i j ne _ _ a b c d => ne (Prod.ext (unique G a c) (unique H b d)),?_⟩
  intro z z' a b
  obtain ⟨i,hi⟩ := retainedCover G ax R L₁ xl xu z a
  obtain ⟨j,hj⟩ := retainedCover H ay R L₂ yl yu z' b
  exact ⟨(i,j),hi,hj⟩

end PhysicalSignedPartition
#print axioms PhysicalSignedPartition.plane
