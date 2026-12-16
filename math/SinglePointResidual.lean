module

public import ScheduledSignedWindow
public import PhysicalSignedPartition

@[expose] public section

/-! Astra 6.2. One signed random variable per point, independent of its
partner's determinant, phase, angle or sign. Its values use the actual
conditional score on the unsigned integer cell. -/
noncomputable section
namespace SinglePointResidual
open Finset Real CoefficientCellLaw SignedCellTransport PhysicalGeometricCells PhysicalSignedPartition
open PhysicalPointTest PhysicalPhaseBudget PhysicalSignedPhase SignedPhysicalScore ScheduledSignedWindow
open PhysicalPairResidual
open scoped Classical

def atRadius {e : ℕ} (o : Request e) (h N : ℕ) (ρ X s : ℝ) (i : ℕ) :=
  let x := node X s (i+1)
  PhysicalPhaseBudget.residual (test o) x (length X s i) h (IntegerPhaseDenominator.z N)
    (IntegerPhaseDenominator.U N ρ) (correctedRef o h x)

def read {e : ℕ} (o : Request e) (h N J : ℕ) (ρ X s : ℝ) (m : ℕ) :=
  if b : ∃i : Fin J,m∈block X s i.val then atRadius o h N ρ X s (Classical.choose b).val m else (test o).read m

theorem onBlock {e : ℕ} (o : Request e) (h N J : ℕ) (ρ X s : ℝ) (xp : 0≤X) (sp : 0<s)
    (m : ℕ) (i : Fin J) (within : m∈block X s i.val) :
    read o h N J ρ X s m=atRadius o h N ρ X s i.val m := by
  let ex : ∃j : Fin J,m∈block X s j.val := ⟨i,within⟩
  rw [read,dif_pos ex]
  have chosen := Classical.choose_spec ex
  have eq : (Classical.choose ex).val=i.val := by
    by_contra ne
    exact disjoint_left.mp (PhysicalGeometricCells.disjoint xp sp ne) chosen within
  rw [eq]

theorem range {k h K e m : ℕ} {w : Window k} (c : PositiveRetainedRectangle.Cell w h K e)
    (o : Request e) (N : ℕ) (ρ : ℝ) (G : Grid m) (i : Slot G) (same : c.ask=o)
    (start : w.start=(chart G i).start) (len : w.len=(chart G i).len) (a : ℕ) (ha : a∈interval w) :
    read o h N G.J ρ G.X G.r a=actualResidual c N ρ a := by
  have id : c.x=node G.X G.r (i.1.val+1) := by
    have s := c.start.symm.trans start;change c.x+1=node G.X G.r (i.1.val+1)+1 at s;omega
  have wd : w.len=length G.X G.r i.1.val := len
  have base : w.start=node G.X G.r (i.1.val+1)+1 := start
  have ii := mem_Ico.mp ha
  rw [base,wd] at ii
  have anti := Nat.floor_mono (PhysicalGeometricCells.down G.xp G.rp (Nat.le_succ i.1.val))
  have blk : a∈block G.X G.r i.1.val := by
    apply mem_Ioc.mpr
    change node G.X G.r (i.1.val+1)≤node G.X G.r i.1.val at anti
    dsimp only [length] at ii;omega
  rw [onBlock o h N G.J ρ G.X G.r G.xp G.rp a i.1 blk]
  simp only [atRadius,actualResidual,same,id,wd]

theorem unit {e : ℕ} (o : Request e) (h N J : ℕ) (ρ X s : ℝ)
    (pos : ∀i : Fin J,0≤correctedRef o h (node X s (i.val+1))) (a : ℕ) :
    |read o h N J ρ X s a|≤1 := by
  unfold read;split
  · rename_i ex
    let j := Classical.choose ex
    let x := node X s (j.val+1)
    let z := IntegerPhaseDenominator.z N
    let U := IntegerPhaseDenominator.U N ρ
    let c := correctedRef o h x
    let f := test o
    let d := a.gcd (DeterminantExceptions.modulus z h)
    have cz : 0≤c := pos j
    have lo := proxyNonneg f x (length X s j.val) h z U cz d
    have hi : proxy f x (length X s j.val) h z U c d≤1 := by
      apply (min_le_left _ _).trans;split
      · exact PhysicalPhaseBudget.cap _ f.read zero_le_one (fun n => (f.unit n).2)
      · exact zero_le_one
    change |f.read a-proxy f x (length X s j.val) h z U c d|≤1
    rw [abs_le];have pr := f.unit a;constructor <;> linarith only [pr.1,pr.2,lo,hi]
  · rw [abs_of_nonneg ((test o).unit a).1];exact ((test o).unit a).2

end SinglePointResidual
#print axioms SinglePointResidual.range
#print axioms SinglePointResidual.unit
