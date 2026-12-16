module

public import PhysicalArchiveHigh
public import MainPrivateEntropyCost
public import MainPrivatePrintedEpochLimit
import all MainPrivateEntropyCost

@[expose] public section

/-! Astra 6.2. Before the first private draw, the public initialized
fields determine a numerical dimension bound. Its leading asymptotic
coefficient is exactly the printed base exponent for every fixed
polynomial size bound on the initialized field and probe metadata. -/
noncomputable section
namespace PhysicalColumnAllowance
open Filter Finset Real FifthWindowCase IntegerInputScales NativeMixedLedger
open MainPrivatePrintedEpochLimit FifthOwnRationalPopulation
open private normalizedSize from MainPrivateEntropyCost
open scoped Classical BigOperators Topology

variable {N k : ℕ} (F : Family N k)

def base (N : ℕ) := 2^baseBits N

def metadata := 5+∑j : FieldSlot k,((F.proposal j).f.natDegree+2+F.probeCount j+(F.bad j).natAbs.size)

def pages := 1+2*base N+2+∑j : FieldSlot k,
  ((F.proposal j).f.natDegree*base N+2+F.probeCount j+(F.bad j).natAbs.size)

theorem positive : 0<pages F := by unfold pages;omega

theorem before_rows : pages F≤metadata F*base N := by
  let Y:=base N
  have one : 1≤Y := Nat.pow_pos (by decide)
  have each (j : FieldSlot k) :
      (F.proposal j).f.natDegree*Y+2+F.probeCount j+(F.bad j).natAbs.size ≤
      ((F.proposal j).f.natDegree+2+F.probeCount j+(F.bad j).natAbs.size)*Y := by
    simp only [Nat.add_mul]
    have leY (a : ℕ) : a≤a*Y := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a one
    have hpr:=leY (F.probeCount j)
    have hb:=leY (F.bad j).natAbs.size
    omega
  have rest:=sum_le_sum (s:=univ) (fun j _=>each j)
  unfold pages metadata
  rw [Nat.add_mul,Finset.sum_mul]
  exact Nat.add_le_add (by omega : 1+2*Y+2≤5*Y) rest

theorem base_log : Tendsto (fun N : ℕ=>log (base N:ℝ)/H N) atTop (𝓝 columnsRate) := by
  have h:=AuxiliaryPrintedScales.alphabetScale (83/100) columnsRate (by norm_num) (by norm_num [columnsRate])
  exact h

theorem sized (power : ℕ) : ∀ᶠ N : ℕ in atTop,∀ k : ℕ,∀F : Family N k,
    metadata F≤N.size^power → (pages F:ℝ)≤exp ((columnsRate+tiny)*H N) := by
  have main := base_log.eventually (gt_mem_nhds (by norm_num [tiny] : columnsRate < columnsRate+tiny/2))
  have «meta» : Tendsto (fun N : ℕ=>(power:ℝ)*(log (N.size:ℝ)/H N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using normalizedSize.const_mul (power:ℝ)
  have room := «meta».eventually (gt_mem_nhds (by norm_num [tiny] : (0:ℝ)<tiny/2))
  filter_upwards [main,room,timeTop.eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 1]
    with N y m hPos size
  intro k F bounded
  have fit:= (before_rows F).trans (Nat.mul_le_mul_right _ bounded)
  have sz : 0<(N.size:ℝ) := Nat.cast_pos.mpr size
  have Ypos : 0<(base N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yl:= (div_lt_iff₀ hPos).mp y
  have ml : (power:ℝ)*log (N.size:ℝ)<(tiny/2)*H N := by
    rw [←mul_div_assoc] at m
    exact (div_lt_iff₀ hPos).mp m
  have joined : log ((N.size:ℝ)^power * (base N:ℝ))≤(columnsRate+tiny)*H N := by
    rw [log_mul (pow_pos sz _).ne' Ypos.ne',log_pow]
    linarith only [yl,ml]
  exact (show (pages F:ℝ)≤(N.size:ℝ)^power*(base N:ℝ) from by exact_mod_cast fit).trans
    ((log_le_iff_le_exp (mul_pos (pow_pos sz _) Ypos)).mp joined)
end PhysicalColumnAllowance
