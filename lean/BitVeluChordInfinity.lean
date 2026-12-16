module

public import BitVeluChordPullback
public import BitVeluInfinityOrder
public import Batteries.Tactic.OpenPrivate
import all RationalMapEmbedding

@[expose] public section

/-! Astra 6.2. A nonidentity kernel translation makes the source line
regular at infinity. The explicit translated rational abscissa gives
the pole estimate, and its cubic equation gives the ordinate estimate.
Only the original line can contribute to the product's pole order. -/
noncomputable section
namespace BitVeluChordInfinity
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup
open EllipticVeluAbscissa EllipticVeluDescent EllipticVeluFixedField EllipticVeluFunctionField
open EllipticFrobeniusDegree EllipticShortFunctionField BitVeluInfinityOrder
open EllipticCoordinateIsomorphism (cubic)
open BitVeluChordPullback BitVeluChordLocal BitVeluAffineLocal
open EllipticVeluFixedField (action_zero)
open BitVeluChordLocal (line)
open private dominant from RationalMapEmbedding
open scoped Classical BigOperators Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 9500000
set_option maxRecDepth 17500

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFinite : Fintype G := Fintype.ofFinite G
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F₀ (a:=a) (b:=b) (K:=K)
local notation "X₀" => xField (C₀ (a:=a) (b:=b) (K:=K))
local notation "Y₀" => yField (C₀ (a:=a) (b:=b) (K:=K))
local notation "ground" => algebraMap K T
local notation "order" => OrderLE A B

theorem rational_const (u : K) : embed A B (RatFunc.C u)=ground u := by
  rw [show (RatFunc.C u : RatFunc K)=algebraMap K[X] (RatFunc K) (C u) from rfl,embed_polynomial]
  exact field_constant u

theorem rational_x : embed A B (RatFunc.X : RatFunc K)=X₀ := by
  rw [show (RatFunc.X : RatFunc K)=algebraMap K[X] (RatFunc K) X from rfl,embed_polynomial]
  exact field_abscissa

private theorem const_order (u : K) : order (ground u) 0 := by
  rw [←rational_const]
  exact order_const A B u

private theorem denominator_order (u : K) : order (X₀-ground u)⁻¹ (-2) := by
  let d : RatFunc K := RatFunc.X-RatFunc.C u
  have deg : d.intDegree=1 := by
    by_cases zero : (RatFunc.C u : RatFunc K)=0
    · simp only [d,zero,sub_zero,RatFunc.intDegree_X]
    · have x0 : (RatFunc.X : RatFunc K)≠0 := fun e=>by
        have h := (RatFunc.intDegree_X (K:=K))
        rw [e,RatFunc.intDegree_zero] at h
        omega
      have low : (-(RatFunc.C u : RatFunc K)).intDegree < (RatFunc.X : RatFunc K).intDegree := by
        simp only [RatFunc.intDegree_neg,RatFunc.intDegree_C,RatFunc.intDegree_X,zero_lt_one]
      have h := (dominant x0 (neg_ne_zero.mpr zero) low).2
      simpa only [d,sub_eq_add_neg,RatFunc.intDegree_X] using h
  have nz : d≠0 := fun e=>by rw [e,RatFunc.intDegree_zero] at deg; omega
  rw [←rational_x,←rational_const,←map_sub,←map_inv₀]
  change order (embed A B d⁻¹) (-2)
  apply (order_rational A B).mpr
  apply weight_exact
  norm_num [rational_inverse_degree nz,deg]

private theorem cube_zero {z : T} (hz : order z 0) : order (z^3) 0 := by
  have square : order (z^2) 0 := by simpa only [pow_two,add_zero] using order_mul A B hz hz
  simpa only [pow_succ _ 2,add_zero] using order_mul A B square hz

private theorem source_equation : Y₀^2=X₀^3+ground A*X₀+ground B := by
  rw [y_square_field,embed_polynomial,cubic,map_add,map_add,map_mul,map_pow]
  change inField (a:=a) (b:=b) (poly A B X)^3+
    inField (a:=a) (b:=b) (poly A B (C A))*inField (a:=a) (b:=b) (poly A B X)+
    inField (a:=a) (b:=b) (poly A B (C B))=_
  rw [field_abscissa,field_constant,field_constant]

variable (source : (model a b).Δ≠0)

private theorem translated_x_order (q : G) (nonzero : q.val≠0) : order (action G source q X₀) 0 := by
  rw [translated_x G source q nonzero]
  let u : K := pointX q.val
  let v : K := pointY q.val
  have upper₁ : order (ground (3*u^2+A)) 0 := const_order _
  rw [map_add,map_mul,map_pow,map_ofNat] at upper₁
  have upper₂ : order (2*(ground v)^2-2*Y₀*ground v) 3 := by
    have v0 : order (ground (2*v^2)) 0 := const_order _
    rw [map_mul,map_pow,map_ofNat] at v0
    have two : order (2:T) 0 := by simpa only [map_ofNat] using (const_order (a:=a) (b:=b) (2:K))
    have y : order Y₀ 3 := order_y A B
    have ty : order (2*Y₀) 3 := by simpa only [zero_add] using order_mul A B two y
    have product : order (2*Y₀*ground v) 3 := by
      simpa only [add_zero] using order_mul A B ty (const_order v)
    exact order_sub A B (order_mono A B v0 (by decide)) product
  have denominator : order (X₀-ground u)⁻¹ (-2) := denominator_order u
  have first : order ((3*(ground u)^2+ground A)/(X₀-ground u)) 0 := by
    rw [div_eq_mul_inv]
    exact order_mono A B (order_mul A B upper₁ denominator) (by decide)
  have second : order ((2*(ground v)^2-2*Y₀*ground v)/(X₀-ground u)^2) 0 := by
    rw [div_eq_mul_inv,←inv_pow]
    have square : order (((X₀-ground u)⁻¹)^2) ((-2)+(-2)) := by
      simpa only [pow_two] using order_mul A B denominator denominator
    exact order_mono A B (order_mul A B upper₂ square) (by decide)
  exact order_add A B (order_add A B (const_order u) first) second

private theorem translated_y_order (q : G) (nonzero : q.val≠0) : order (action G source q Y₀) 0 := by
  apply order_square_reflects A B
  have eq := congrArg (action G source q) (source_equation (a:=a) (b:=b) (K:=K))
  simp only [map_pow,map_add,map_mul,AlgEquiv.commutes] at eq
  rw [eq]
  have x0 := translated_x_order G source q nonzero
  have prod : order (ground A*action G source q X₀) 0 := order_mul A B (const_order A) x0
  exact order_add A B (order_add A B (cube_zero x0) prod) (const_order B)

include source in
private theorem nonzero_chord_order (m c : K) (q : G) (hq : q≠0) : order (chord G m c q) 0 := by
  have hv : q.val≠0 := fun e=>hq (Subtype.ext e)
  rw [←translate_line G source,sourceLine,line,map_sub,map_sub,map_mul]
  simp only [AlgEquiv.commutes]
  exact order_sub A B (order_sub A B (translated_y_order G source q hv)
    (order_mul A B (const_order m) (translated_x_order G source q hv))) (const_order c)

include source in
private theorem original_order (m c : K) : order (chord G m c 0) 3 := by
  rw [←translate_line G source,action_zero,sourceLine,line]
  have x0 : order X₀ 2 := by rw [←rational_x]; exact order_x A B
  have prod : order (ground m*X₀) 2 := order_mul A B (const_order m) x0
  exact order_sub A B (order_sub A B (order_y A B) (order_mono A B prod (by decide)))
    (order_mono A B (const_order c) (by decide))

include source in
private theorem product_order_zero (m c : K) (s : Finset G) (outside : ∀ q∈s,q≠0) :
    order (∏ q∈s,chord G m c q) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    simpa only [map_one] using (const_order (a:=a) (b:=b) (1:K))
  | @insert q rest absent ih =>
    rw [Finset.prod_insert absent]
    exact order_mul A B (nonzero_chord_order G source m c q (outside q (Finset.mem_insert_self _ _)))
      (ih (fun t ht=>outside t (Finset.mem_insert_of_mem ht)))

include source in
/-- The pole at infinity of the literal translated chord product has
order at most three regardless of the size of the kernel. -/
theorem product_order (m c : K) : order (∏ q : G,chord G m c q) 3 := by
  rw [←Finset.mul_prod_erase (s:=Finset.univ) _ (Finset.mem_univ (0:G))]
  exact order_mul A B (original_order G source m c)
    (product_order_zero G source m c _ (fun _ h=>Finset.ne_of_mem_erase h))

end BitVeluChordInfinity

set_option linter.hashCommand false in
#print axioms BitVeluChordInfinity.product_order
