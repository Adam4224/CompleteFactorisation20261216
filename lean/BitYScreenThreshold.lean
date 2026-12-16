module

public import BitYScreenState

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open BitYSeed BitYFeasible
open BitPrivateBandTest (tag share quota middle width member)
open FifthOwnRationalPopulation (normTargetBits)
open BitSeedSelection.IntegerSchedule (mainBase mainTop)

variable {S : Type} {E : S → T} {W n d : S → ℕ} {r : S → ℚ} {h : S → Fin 5}

theorem fracDiv (x : Fraction E W r) (y : Bounded E W d) :
    Fraction E W (fun s => r s / (d s:ℚ)) := by
  have inv : Fraction E W (fun s => 1/(d s:ℚ)) := by
    have one : Bounded E W (fun _ => 1) := .const 1
    refine ⟨_,_,one.sub (one.num.sub y.num),one.max y,fun s => by omega,fun s => ?_⟩
    by_cases p : d s = 0
    · simp [p]
    · have pos : 1≤d s := by omega
      simp [Nat.sub_eq_zero_of_le pos,max_eq_right pos]
  simpa only [one_div,← div_eq_mul_inv] using x.mul inv

theorem fracFloor (x : Fraction E W r) : Bounded E W (fun s => ⌊r s⌋₊) := by
  obtain ⟨a,b,ha,hb,p,eq⟩ := x
  have h : (fun s => ⌊r s⌋₊) = fun s => a s/b s := by
    funext s
    rw [eq,Nat.floor_div_eq_div]
  rw [h]
  exact ha.div hb.num

theorem bandTag (u : Num E W n) (v : Bounded E W (fun s=>(h s).val)) :
    Bounded E W (fun s=>tag (n s) (h s)) := by
  let j := v.add (.const 1)
  simpa only [tag,pow_two] using (((j.mul j).mul (top u)).div (.const 36))

theorem mass (v : Bounded E W (fun s=>(h s).val)) :
    Fraction E W (fun s=>share (h s)) := by
  let j := v.add (.const 1)
  have z := (Fraction.nat (j.mul j)).div 55 (by norm_num)
  simpa only [share,pow_two,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using z

theorem targetBits (u : Num E W n) : Bounded E W (fun s=>normTargetBits (n s)) :=
  (((Bounded.mk u.size u.width).sub (.const 1)).div (.const 2)).sub (.const 2)

theorem quotaBound (u : Num E W n) (v : Bounded E W (fun s=>(h s).val)) :
    Bounded E W (fun s=>quota (n s) (h s)) := by
  let one : Fraction E W (fun _ => 1) := .const _ (by norm_num)
  let e := fracDiv one ⟨u.size.size,u.size.width⟩
  exact (fracDiv (((one.add e).mul (mass v)).mul (.nat (targetBits u))) (bandTag u v)).ceil

theorem middleBound (u : Num E W n) (v : Bounded E W (fun s=>(h s).val)) :
    Bounded E W (fun s=>middle (n s) (h s)) :=
  fracFloor (fracDiv ((mass v).mul (.nat (targetBits u))) (quotaBound u v))

theorem widthBound (u : Num E W n) (v : Bounded E W (fun s=>(h s).val)) :
    Bounded E W (fun s=>width (n s) (h s)) := by
  simpa only [BitPrivateBandTest.width,pow_two] using (bandTag u v).div (u.size.size.mul u.size.size)
structure Band where
  N : ℕ
  j : Fin 5

def Band.input (p : Band) := T.pair (num p.N) (num p.j.val)
def Band.scale (p : Band) := p.N.size
def Band.result (p : Band) := T.pair (num (BitLiteralWindowScan.base p.N p.j)) (num (2^tag p.N p.j))

theorem bandN : Num Band.input Band.scale Band.N := ⟨Small.scale,Fast.input.left⟩
theorem bandJ : Bounded Band.input Band.scale (fun p => p.j.val) := by
  have h : Small Band.scale (fun p => p.j.val) := (Small.const 4).mono (fun p => by omega)
  exact ⟨Num.of_small h Fast.input.right,h⟩

theorem cutoffFast : Fast Band.input Band.scale Band.result := by
  have t := (bandTag bandN bandJ).power
  have c := (baseCost bandN).power
  have b : Num Band.input Band.scale (fun p=>BitLiteralWindowScan.base p.N p.j) :=
    (c.branch t c t).eq (fun p => (min_def _ _).symm)
  exact b.fast.pair t.fast
end BitYScreen
#print axioms BitYScreen.middleBound
