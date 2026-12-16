module

public import ShortScorePhysicalWidth
public import PhysicalSignedPartition

@[expose] public section

/-! Astra 6.2. The complete equal-log mesh on both physical coordinates. -/

noncomputable section
namespace FifthMeshCover
open Finset Real ShortScorePhysicalWidth PhysicalGeometricCells PhysicalSignedPartition
open CoefficientCellLaw PhysicalCellCover CoefficientPhaseLattice CoefficientRectangles
open BinaryCoefficientLaw PhysicalCoefficientGrid
open scoped Classical

structure Mesh (m : ℕ) where
  X : ℝ
  y : ℝ
  C : ℝ
  η : ℝ
  outer : 0≤X
  scale : 0<y
  η0 : 0<η
  η1 : η≤1
  room : log (1+η)≤C*log y
  wide : ∀ i : Fin (steps (C*log y) η),
    2*m≤length X (relativeStep (C*log y) η) i.val

namespace Mesh

variable {m : ℕ} (M : Mesh m)

def grid : Grid m :=
  ⟨M.X,relativeStep (M.C*log M.y) M.η,steps (M.C*log M.y) M.η,M.outer,
    (div_pos M.η0 (by norm_num)).trans_le (equalSteps M.η0 M.η1 M.room).2.1,M.wide⟩

abbrev Slot := PhysicalSignedPartition.Slot M.grid

def chart (i : M.Slot) : Interval m := PhysicalSignedPartition.chart M.grid i

def lower : ℝ := M.X/M.y^M.C

theorem lowerNonneg : 0≤M.lower := div_nonneg M.outer (rpow_nonneg M.scale.le _)

theorem endpoints : node M.grid.X M.grid.r M.grid.J=⌊M.lower⌋₊ ∧ node M.grid.X M.grid.r 0=⌊M.X⌋₊ := by
  constructor
  · change ⌊level M.X (relativeStep (M.C*log M.y) M.η) (steps (M.C*log M.y) M.η)⌋₊=⌊M.lower⌋₊
    rw [(equalBoundary M.outer M.scale M.η0 M.η1 M.room).1]
    rfl
  · simp [node,level,grid]

/-- Both reflections cover exactly the same unsigned radial band, with a
strict inner endpoint and a weak outer endpoint. -/
theorem chartCover (z : ℤ) : (∃ i : M.Slot,PhysicalCellCover.member (M.chart i) z) ↔
    M.lower< |(z:ℝ)| ∧ |(z:ℝ)| ≤M.X := by
  have cast : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have lo : ⌊M.lower⌋₊<z.natAbs ↔ M.lower<(z.natAbs:ℝ) := by
    constructor
    · intro h
      have le : (⌊M.lower⌋₊:ℝ)+1≤(z.natAbs:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      exact (Nat.lt_floor_add_one M.lower).trans_le le
    · intro h
      exact_mod_cast (Nat.floor_le M.lowerNonneg).trans_lt h
  have hi : z.natAbs≤⌊M.X⌋₊ ↔ (z.natAbs:ℝ)≤M.X := by
    constructor
    · intro h
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le M.outer)
    · exact Nat.le_floor
  constructor
  · rintro ⟨i,inChart⟩
    have inBlock := ((PhysicalSignedPartition.charIff M.grid i z).mp inChart).1
    obtain ⟨above,below⟩ := (PhysicalGeometricCells.covers M.grid.xp M.grid.rp M.grid.J z.natAbs).mp
      ⟨i.1.val,i.1.isLt,inBlock⟩
    rw [M.endpoints.1] at above
    rw [M.endpoints.2] at below
    rw [←cast]
    exact ⟨lo.mp above,hi.mp below⟩
  · rw [←cast]
    rintro ⟨above,below⟩
    apply PhysicalSignedPartition.radial M.grid z
    · rwa [M.endpoints.1,lo]
    · rwa [M.endpoints.2,hi]

theorem chartUnique {i j : M.Slot} {z : ℤ} (hi : PhysicalCellCover.member (M.chart i) z)
    (hj : PhysicalCellCover.member (M.chart j) z) : i=j := PhysicalSignedPartition.unique M.grid hi hj

end Mesh

section ActualGround

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
variable (L : Mesh (a.h.natAbs*r.k.natAbs)) (V : Mesh (a.h'.natAbs*r.k.natAbs))

/-- The original lattice ground in one of the four reflected rectangles. -/
def rectangle (i : L.Slot×V.Slot) : Finset (Tags g n r) :=
  PhysicalCellCover.ground g n r a (L.chart i.1) (V.chart i.2)

def rectangles : Finset (Tags g n r) := univ.biUnion (rectangle g n r a L V)

theorem groundCover (p : Tags g n r) : p∈rectangles g n r a L V ↔
    L.lower< |(xval g n r a p:ℝ)| ∧ |(xval g n r a p:ℝ)| ≤L.X ∧
    V.lower< |(yval g n r a p:ℝ)| ∧ |(yval g n r a p:ℝ)| ≤V.X := by
  constructor
  · intro h
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp h
    obtain ⟨h₁,h₂⟩ := (groundIff g n r a (L.chart i.1) (V.chart i.2) p).mp hit
    obtain ⟨above₁,below₁⟩ := (L.chartCover _).mp ⟨i.1,h₁⟩
    obtain ⟨above₂,below₂⟩ := (V.chartCover _).mp ⟨i.2,h₂⟩
    exact ⟨above₁,below₁,above₂,below₂⟩
  · rintro ⟨above₁,below₁,above₂,below₂⟩
    obtain ⟨i,hi⟩ := (L.chartCover _).mpr ⟨above₁,below₁⟩
    obtain ⟨j,hj⟩ := (V.chartCover _).mpr ⟨above₂,below₂⟩
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,
      (groundIff g n r a (L.chart i) (V.chart j) p).mpr ⟨hi,hj⟩⟩

theorem groundDisjoint :
    (Set.univ : Set (L.Slot×V.Slot)).PairwiseDisjoint (rectangle g n r a L V) := by
  intro i _ j _ unequal
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨l₁,v₁⟩ := (groundIff g n r a (L.chart i.1) (V.chart i.2) p).mp hp
  obtain ⟨l₂,v₂⟩ := (groundIff g n r a (L.chart j.1) (V.chart j.2) p).mp hq
  exact unequal (Prod.ext (L.chartUnique l₁ l₂) (V.chartUnique v₁ v₂))

theorem missingGround (p : Tags g n r) (no : p∉rectangles g n r a L V) :
    L.X< |(xval g n r a p:ℝ)| ∨ |(xval g n r a p:ℝ)| ≤L.lower ∨
    V.X< |(yval g n r a p:ℝ)| ∨ |(yval g n r a p:ℝ)| ≤V.lower := by
  by_contra! stay
  exact no ((groundCover g n r a L V p).mpr ⟨stay.2.1,stay.1,stay.2.2.2,stay.2.2.1⟩)

private theorem movedOutside {z c bound d : ℝ} (reach : d+|c|≤bound) (big : bound< |z|) :
    d< |z-c| := by
  have triangle := abs_add_le (z-c) c
  rw [sub_add_cancel] at triangle
  linarith

/-- Any omitted physical point lies in the tail or central-strip event of
the original Gaussian grid. The center and width are for its own tag. -/
theorem outsideOfMissing {R L₁ L₂ : ℝ} (p : Tags g n r)
    (xc : |(X g n r a p.1).center|≤L.X/2)
    (xw : R*(X g n r a p.1).width≤L.X/2)
    (yc : |(Y g n r a p.1).center|≤V.X/2)
    (yw : R*(Y g n r a p.1).width≤V.X/2)
    (xl : L.lower≤L₁) (yl : V.lower≤L₂)
    (no : p∉rectangles g n r a L V) :
    p∈PhysicalPairOmission.outside g n r a R L₁ L₂ := by
  obtain ⟨xp,yp⟩ := PhysicalCellCover.position g n r a p
  simp only [PhysicalPairOmission.outside, PhysicalGaussianTails.bad, Set.mem_setOf_eq,
    Set.mem_union, PhysicalGaussianTails.left, PhysicalGaussianTails.right,
    PhysicalGaussianTails.outside, PhysicalGaussianTails.small, xp, yp]
  rcases missingGround g n r a L V p no with xBig | xSmall | yBig | ySmall
  · exact Or.inl (Or.inl (movedOutside (by linarith) xBig))
  · exact Or.inr (Or.inl (xSmall.trans xl))
  · exact Or.inl (Or.inr (movedOutside (by linarith) yBig))
  · exact Or.inr (Or.inr (ySmall.trans yl))

end ActualGround

end FifthMeshCover

#print axioms FifthMeshCover.Mesh.chartCover
#print axioms FifthMeshCover.groundCover
#print axioms FifthMeshCover.groundDisjoint
#print axioms FifthMeshCover.missingGround
#print axioms FifthMeshCover.outsideOfMissing
