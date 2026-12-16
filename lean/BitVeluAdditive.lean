module

public import BitVeluChordShape
public import BitVeluNonbranchFiber
public import Batteries.Tactic.OpenPrivate
import all BitVeluChordLocal
import all EllipticVeluOrdinate
import all EllipticVeluPointMap

@[expose] public section

/-! Astra 6.2. The literal finite-kernel Vélu map preserves addition.
The descended norm gives a genuine target chord through the three
images of a generic source chord. Point-level coset invariance then
extends the identity to every pair, including the kernel. -/
noncomputable section
namespace BitVeluAdditive
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluFunctionField EllipticVeluPolynomial
open EllipticVeluAffineDescent BitVeluChordShape BitVeluChordNoPole BitVeluNonbranchFiber
open FastEllipticModelFibres (modelEquation)
open WeierstrassCurve.Affine
open EllipticFrobeniusGroup (smooth_ext)
open private coordinates_formula from EllipticVeluPointMap
open EllipticVeluPointMap (value)
open private affine_sum_x from BitVeluChordLocal
open private secantY from EllipticVeluOrdinate
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 11000000
set_option maxRecDepth 20000

section Chords
variable {K : Type*} [Field K]

private theorem line_of_numerator {P Q : K[X]} (linear : P.natDegree≤1) (constant : Q.natDegree=0)
    (nonzero : P≠0 ∨ Q≠0) {x₁ x₂ x₃ y₁ y₂ y₃ : K} (distinct : x₁≠x₂)
    (v₁ : P.eval x₁+y₁*Q.eval x₁=0) (v₂ : P.eval x₂+y₂*Q.eval x₂=0)
    (v₃ : P.eval x₃+y₃*Q.eval x₃=0) :
    ∃ m c : K,y₁=m*x₁+c ∧ y₂=m*x₂+c ∧ y₃=m*x₃+c := by
  obtain ⟨r,s,shape⟩ := exists_eq_X_add_C_of_natDegree_le_one linear
  let d := Q.coeff 0
  have vertical : Q=C d := eq_C_of_natDegree_eq_zero constant
  simp only [shape,vertical,eval_add,eval_mul,eval_C,eval_X] at v₁ v₂ v₃
  have d0 : d≠0 := by
    intro e
    have r0 : r=0 := (mul_eq_zero.mp (show r*(x₁-x₂)=0 by
      rw [e,mul_zero,add_zero] at v₁ v₂
      linear_combination v₁-v₂)).resolve_right (sub_ne_zero.mpr distinct)
    have s0 : s=0 := by simpa only [r0,e,zero_mul,mul_zero,zero_add,add_zero] using v₁
    exact nonzero.elim (fun h=>h (by simp only [shape,r0,s0,map_zero,zero_mul,add_zero]))
      (fun h=>h (by simp only [vertical,e,map_zero]))
  have solution (x y : K) (v : r*x+s+y*d=0) : y=(-r/d)*x+(-s/d) := by
    apply mul_right_cancel₀ d0
    calc
      y*d = -(r*x+s) := by linear_combination v
      _ = ((-r/d)*x+(-s/d))*d := by field_simp [d0]; ring
  exact ⟨-r/d,-s/d,solution _ _ v₁,solution _ _ v₂,solution _ _ v₃⟩

end Chords

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}

private theorem point_chord {P Q R : Points K a b} (hp : P≠0) (hq : Q≠0) (hr : R≠0)
    (dPQ : pointX P≠pointX Q) (dRP : pointX R≠pointX P) (dRQ : pointX R≠pointX Q)
    {m c : K} (lineP : pointY P=m*pointX P+c) (lineQ : pointY Q=m*pointX Q+c)
    (lineR : pointY R=m*pointX R+c) : P+Q= -R := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ nonsingP =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some _ _ nonsingQ =>
      cases R with
      | zero => exact (hr rfl).elim
      | some _ _ nonsingR =>
        exact third_chord nonsingP nonsingQ nonsingR dPQ dRP dRQ lineP lineQ lineR

private theorem source_secant {P Q : Points K a b} (hp : P≠0) (hq : Q≠0) (different : pointX P≠pointX Q) :
    ∃ m c : K,pointY P=m*pointX P+c ∧ pointY Q=m*pointX Q+c ∧
      pointY (-(P+Q))=m*pointX (-(P+Q))+c := by
  let m := (pointY P-pointY Q)/(pointX P-pointX Q)
  let c := pointY P-m*pointX P
  refine ⟨m,c,?_,?_,?_⟩
  · dsimp only [c]
    ring
  · have e : m*(pointX P-pointX Q)=pointY P-pointY Q :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr different)
    dsimp only [c]
    linear_combination e
  · rw [x_neg,y_neg,affine_sum_x hp hq different,secantY hp hq different]
    change -(m*(2*pointX P+pointX Q)-m^3-pointY P)=m*(m^2-pointX P-pointX Q)+c
    dsimp only [c]
    ring

private theorem infinite_points (source : (model a b).Δ≠0) : Infinite (Points K a b) := by
  apply Infinite.of_surjective (fun P : Points K a b=>pointX P)
  intro x
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+coefficient a K*x+coefficient b K) (by decide : 0<2)
  have eq : (baseChanged K a b).toAffine.Equation x y := by
    rw [baseChangedModel, equation_iff]
    simpa only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add, coefficient] using e
  exact ⟨Point.some x y (((baseChanged K a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (smooth_ext K a b source)).mp eq),rfl⟩

variable (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
variable (two : (2:K)≠0) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0) (source : (model a b).Δ≠0)

local notation "f" => value G stable two three unit source
local instance kernelFinite : Fintype G := Fintype.ofFinite G

private theorem generic_chord_case (P Q : Points K a b) (offP : P∉G) (offQ : Q∉G) (offR : -(P+Q)∉G)
    (different : pointX P≠pointX Q) (pq : pointX (f P)≠pointX (f Q))
    (rp : pointX (f (-(P+Q)))≠pointX (f P)) (rq : pointX (f (-(P+Q)))≠pointX (f Q)) :
    f (P+Q)=f P+f Q := by
  have p0 : P≠0 := fun e=>offP (e.symm ▸ G.zero_mem)
  have q0 : Q≠0 := fun e=>offQ (e.symm ▸ G.zero_mem)
  obtain ⟨m,c,Pline,Qline,Rline⟩ := source_secant p0 q0 different
  obtain ⟨_,norm,R,lin,k,nonzero⟩ := norm_shape G source two stable three unit m c
  have incident (V : Points K a b) (away : V∉G) (onLine : pointY V=m*pointX V+c) :
      R.P.eval (pointX (f V))+pointY (f V)*R.Q.eval (pointX (f V))=0 := by
    change R.P.eval (xCoord (coordinates (f V)))+
      yCoord (coordinates (f V))*R.Q.eval (xCoord (coordinates (f V)))=0
    rw [coordinates_formula]
    exact vanishes_at G source two R norm away onLine
  obtain ⟨s,d,hitP,hitQ,hitR⟩ := line_of_numerator lin k nonzero pq
    (incident P offP Pline) (incident Q offQ Qline) (incident _ offR Rline)
  have image_nonzero (V : Points K a b) (away : V∉G) : f V≠0 :=
    fun e=>away ((EllipticVeluPointMap.kernel G stable two three unit source V).mp e)
  have e := point_chord (image_nonzero P offP) (image_nonzero Q offQ) (image_nonzero _ offR)
    pq rp rq (m:=s) (c:=d) hitP hitQ hitR
  rw [EllipticVeluPointMap.odd G stable two three unit source,neg_neg] at e
  exact e.symm

/-- The actual point map of any eligible finite kernel is additive. -/
theorem additive (P Q : Points K a b) : f (P+Q)=f P+f Q := by
  letI : Infinite (Points K a b) := infinite_points source
  apply add_of_cofinite f G
    (fun V h=>(EllipticVeluPointMap.kernel G stable two three unit source V).mpr h)
    (fun V W h=>EllipticVeluPointMap.coset G stable two three unit source V ⟨W,h⟩)
    (EllipticVeluPointMap.odd G stable two three unit source)
  intro W offW
  obtain ⟨bad,finite,law⟩ := generic_pairs G stable two three unit source W offW
  refine ⟨bad,finite,fun V good=>?_⟩
  obtain ⟨offV,_,offSum,sourceDiff,diff₁₂,diff₃₁,diff₃₂⟩ := law V good
  exact generic_chord_case G stable two three unit source V W offV offW offSum
    sourceDiff diff₁₂ diff₃₁ diff₃₂

end BitVeluAdditive

set_option linter.hashCommand false in
#print axioms BitVeluAdditive.additive
