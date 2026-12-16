module

public import RootGridPairs
public import StrongConcentration

@[expose] public section

/-! Astra 6.2. Count the actual thin ordered pairs by the populations of
their rational cells. The determinant calculation includes the Q/M factor. -/
noncomputable section
namespace GridPointCounts
open Finset RootGridPairs
open scoped BigOperators Classical

theorem determinant (a₁ b₁ a₂ b₂ r Q M V J : ℝ) (mp : 0<M) (vp : 0<V)
    (jp : 0<J) (qz : 0≤Q) (qm : Q≤M) (thin : |a₁*b₂-a₂*b₁|≤V^2/J) :
    |(J*b₁/V)*(J*(r*b₂-Q*a₂)/(M*V))-
     (J*b₂/V)*(J*(r*b₁-Q*a₁)/(M*V))|≤J := by
  have eq : (J*b₁/V)*(J*(r*b₂-Q*a₂)/(M*V))-(J*b₂/V)*(J*(r*b₁-Q*a₁)/(M*V)) =
      J*(Q/M)*(J*(a₁*b₂-a₂*b₁)/V^2) := by field_simp [mp.ne',vp.ne'] <;> ring
  rw [eq,abs_mul,abs_mul,abs_of_pos jp,abs_of_nonneg (div_nonneg qz mp.le),abs_div,abs_mul,
    abs_of_pos jp,abs_of_pos (sq_pos_of_pos vp)]
  have low : J*|a₁*b₂-a₂*b₁|/V^2≤1 := by
    apply (div_le_iff₀ (sq_pos_of_pos vp)).mpr
    rw [one_mul,mul_comm]
    exact (le_div_iff₀ jp).mp thin
  have high : J*(Q/M)≤J := mul_le_of_le_one_right jp.le ((div_le_one mp).mpr qm)
  exact (mul_le_of_le_one_right (mul_nonneg jp.le (div_nonneg qz mp.le)) low).trans high

variable {α : Type*} [DecidableEq α]
def population (P : Finset α) (key : α→Cell) (i : Cell) :=
  ((P.filter (fun x => key x=i)).card:ℝ)

theorem byCell (P : Finset α) (G : Finset Cell) (key : α→Cell) (cover : ∀x∈P,key x∈G)
    (f : Cell→ℝ) : (∑x∈P,f (key x))=∑i∈G,population P key i*f i := by
  rw [←sum_fiberwise_of_maps_to cover (fun x => f (key x))]
  apply sum_congr rfl;intro i _
  calc
    _ = ∑ _x∈P.filter (fun x => key x=i), f i :=
      sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
    _ = _ := by simp [population]

theorem regroup (P : Finset α) (G : Finset Cell) (key : α→Cell) (cover : ∀x∈P,key x∈G)
    (edge : Cell→Cell→Prop) :
    (∑x∈P,∑y∈P,if edge (key x) (key y) then (1:ℝ) else 0)=
    ∑i∈G,∑j∈G.filter (edge i),population P key i*population P key j := by
  let n := population P key
  have inner (i : Cell) : (∑y∈P,if edge i (key y) then (1:ℝ) else 0)=∑j∈G.filter (edge i),n j := by
    rw [byCell P G key cover (fun j => if edge i j then (1:ℝ) else 0),sum_filter]
    apply sum_congr rfl;intro j _
    by_cases hit : edge i j <;> simp [hit,n]
  simp_rw [inner]
  rw [byCell P G key cover (fun i => ∑j∈G.filter (edge i),n j)]
  simp only [mul_sum,n]

theorem thin (P : Finset α) (J : ℕ) (jp : 0<J) (key : α→Cell)
    (cover : ∀x∈P,key x∈grid J) (thinSet : α→Finset α)
    (contained : ∀x∈P,∀y∈P,y∈thinSet x → near J (key x) (key y)) :
    (StrongConcentration.thinCount P thinSet:ℝ) ≤
       ((13*J:ℕ):ℝ)*∑i∈grid J,(population P key i)^2 := by
  have est (x) (hx : x∈P) :
      ((P.filter (·∈thinSet x)).card:ℝ)≤∑y∈P,if near J (key x) (key y) then (1:ℝ) else 0 := by
    rw [show ((P.filter (·∈thinSet x)).card:ℝ)=
      ∑ _y∈P.filter (·∈thinSet x),(1:ℝ) by simp,sum_filter]
    apply sum_le_sum;intro y hy
    by_cases inT : y∈thinSet x
    · simp [inT,contained x hx y hy inT]
    · rw [if_neg inT]
      split <;> norm_num
  simp only [StrongConcentration.thinCount,Nat.cast_sum]
  exact (sum_le_sum est).trans ((regroup P (grid J) key cover (near J)) ▸
    thinCells jp (population P key))

end GridPointCounts
#print axioms GridPointCounts.determinant
#print axioms GridPointCounts.thin
