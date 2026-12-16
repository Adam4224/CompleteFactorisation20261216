module

public import BitGenusCMCrossRatios
public import BitGenusThetaQuadratic

@[expose] public section

/-! The projected periodic divisor has a quadratic parametrization
compatible with the same line and scalar embedding used in descent. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open BitGenusThetaSections BitGenusCurveDescent

def netSpace := Submodule.span (κ D.place.V) (Set.range (sec D J ord reg))

theorem net_mem (t : A J) : sec D J ord reg t ∈ netSpace D J ord reg :=
  Submodule.subset_span ⟨t,rfl⟩

theorem net_small :
    Module.Finite (κ D.place.V) (netSpace D J ord reg) ∧
    finrank (κ D.place.V) (netSpace D J ord reg) ≤ 3 := by
  have le : netSpace D J ord reg ≤ (onTheta D J ord reg).range :=
    Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact sec_mem D J ord reg t)
  obtain ⟨fin,dim⟩ := restrict_dim D J ord reg
  exact ⟨Submodule.finiteDimensional_of_le le,(Submodule.finrank_mono le).trans dim⟩

theorem net_mul : ∀ f ∈ netSpace D J ord reg, ∀ g ∈ netSpace D J ord reg,
    f*g ∈ evenFour D J ord reg := by
  let E := evenFour D J ord reg
  unfold netSpace
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j,rfl⟩ := hg
      exact sec_product D J ord reg i j
    | zero => rw [mul_zero]; exact E.zero_mem
    | add _ _ _ _ a b => rw [mul_add]; exact E.add_mem a b
    | smul c _ _ a => rw [mul_smul_comm]; exact E.smul_mem c a
  | zero => intro g _; rw [zero_mul]; exact E.zero_mem
  | add _ _ _ _ a b => intro g h; rw [add_mul]; exact E.add_mem (a _ h) (b _ h)
  | smul c _ _ a => intro g h; rw [smul_mul_assoc]; exact E.smul_mem c (a _ h)

abbrev ordinate (B : Line p (Closure p) (curve D J ord reg)) :
    (thetaSet D J ord reg).S → Option (Closure p) := B.q

theorem chord_for (B : Line p (Closure p) (curve D J ord reg)) (u v : Option (Closure p))
    (ne : u ≠ v) : ∃ t : A J, ∀ z, sec D J ord reg t z = 0 ↔
      ordinate D J ord reg B z = u ∨ ordinate D J ord reg B z = v := by
  let T := thetaSet D J ord reg
  have onto : Function.Surjective (ordinate D J ord reg B) := B.onto
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  have ny : y ≠ T.flip x := fun e => ne ((B.fibers _ _).mpr (.inr e)).symm
  refine ⟨T.sum (x,y),fun z => ?_⟩
  exact ((paired_zero D J ord reg _ _).trans (T.secant x y z ny)).trans
    (or_congr (B.fibers x z).symm (B.fibers y z).symm)

def net (B : Line p (Closure p) (curve D J ord reg)) :
    Net (ordinate D J ord reg B) (κ D.place.V) where
  V := netSpace D J ord reg
  E := evenFour D J ord reg
  small := net_small D J ord reg
  even := even_bound D J ord reg
  mul := net_mul D J ord reg
  chord i j ne := by
    obtain ⟨t,h⟩ := chord_for D J ord reg B i j ne
    exact ⟨_,net_mem D J ord reg t,h⟩

structure Chart where
  line : Line p (Closure p) (curve D J ord reg)
  data : ProjectionData (ordinate D J ord reg line) (residueEmbedding D)
  same : data.toNet = net D J ord reg line
  col : A J
  den : data.d = sec D J ord reg col
  centre : (thetaSet D J ord reg).S
  fixed : F J centre.val = centre.val
  regular : centre ≠ (thetaSet D J ord reg).flip centre
  infinity : line.q centre = none

theorem chart_exists : Nonempty (Chart D J ord reg) := by
  let T := thetaSet D J ord reg
  obtain ⟨x,y,fx,fy,nx,ny⟩ := anchors D J ord reg
  obtain ⟨B,c,_,e⟩ := secant_line D J ord reg x y fx fy nx ny
  let q := ordinate D J ord reg B
  let j := residueEmbedding D
  let i := T.sum (x,x)
  let d := sec D J ord reg i
  let m := sec D J ord reg (T.sum (x,y))
  have formula (z : T.S) : (q z).map j = (Theta.project m d z).map (c * ·) := e z
  have pole (z : T.S) : d z = 0 ↔ q z = none := by
    have eq := formula z
    cases hz : q z <;> rw [hz,Theta.project] at eq <;> split at eq <;> simp at eq <;> simp [*]
  have zero (z : T.S) (h : q z = none) : (c • m) z = 0 := by
    have u := (paired_zero D J ord reg i z.val).mp ((pole z).mpr h)
    have v := (T.secant x x z nx).mp u
    have a := (paired_zero D J ord reg (T.sum (x,y)) z.val).mpr
      ((T.secant x y z (fun h => ny (.inr h))).mpr (.inl (v.elim id id)))
    exact mul_eq_zero_of_right _ a
  have ratio (z : T.S) (t) (hz : q z = some t) : (c • m) z = j t * d z := by
    have ne : d z ≠ 0 := fun h => by rw [(pole _).mp h] at hz; contradiction
    have eq := formula z
    rw [hz,Option.map_some,Theta.project,ite_eq_right ne,Option.map_some] at eq
    rw [Pi.smul_apply,smul_eq_mul,Option.some.inj eq,mul_assoc,div_mul_cancel₀ _ ne]
  have inf : q x = none := (pole _).mp ((paired_zero D J ord reg _ _).mpr
    ((T.secant x x x nx).mpr (.inl (.inl rfl))))
  refine ⟨B,⟨net D J ord reg B,B.onto,c • m,d,
    (netSpace D J ord reg).smul_mem c (net_mem D J ord reg _),net_mem D J ord reg _,
    pole,zero,ratio,?_⟩,rfl,i,rfl,x,fx,nx,inf⟩
  intro a b ab
  obtain ⟨t,h⟩ := chord_for D J ord reg B (some a) (some b) (mt Option.some.inj ab)
  exact ⟨_,net_mem D J ord reg t,h,fun z w => cross_ratios D J ord reg i t z.val w.val⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.chart_exists
