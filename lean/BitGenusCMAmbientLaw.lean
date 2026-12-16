module

public import BitGenusCMCurveGrowth
public import BitGenusCMPeriodicIso

@[expose] public section

/-! Biquadratic addition, separation and translation on the actual periodic parameters. -/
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
open Projective

def coords (x : A J) := (frame D J).model.vec (embed D J x)

theorem coords_law : Law (coords D J) := by
  let B := (frame D J).model
  refine ⟨fun x => B.vne _,?_⟩
  intro X f g z
  obtain ⟨j,hj⟩ := B.complete (embed D J (f z)) (embed D J (g z))
  choose c eq using fun x => B.col_vec (embed D J (f x)) (embed D J (g x)) j
  have ne : c z ≠ 0 := fun e => hj ((eq z).trans (by rw [e,zero_smul]))
  refine ⟨c,ne,fun i => ?_⟩
  let U := fun x => coords D J (f x)
  let W := fun x => coords D J (g x)
  have e (x : X) : c x * coords D J (f x + g x) i = (frame D J).form (U x) (W x) i j := by
    unfold coords
    rw [map_add]
    exact (congrFun (eq x) i).symm
  simp only [e,Frame.form]
  refine Rep.sum _ (fun s => Rep.sum _ fun t => ?_)
  let L := surface D J
  exact (((Rep.coord U (i - L.rep s)).mul (Rep.coord U (j + L.rep s))).scalar _).tensor
    ((Rep.coord W (i - L.rep t)).mul (Rep.coord W (-j + L.rep t)))

include ord in
theorem coords_sep (x y : A J) : ∃ f, Rep (coords D J) 1 f ∧ f x ≠ 0 ∧
    (x ≠ y → f y = 0) := by
  obtain ⟨f,r,h,k⟩ := Model.separate (D := (frame D J).model) (embed D J x) (embed D J y)
  exact ⟨fun z => f (coords D J z),⟨f,r,fun _ => rfl⟩,h.trans_ne one_ne_zero,
    fun e => k ((injective D J ord).ne e)⟩

theorem coords_rep (x : A J) : ∃ a : κ D.place.V, a ≠ 0 ∧
    coords D J x = a • (sectionData D J).coord (representative D J x) :=
  (frame D J).model.param_vec _

theorem coords_cut (x : A J) (hx : x ∉ (thetaSet D J ord reg).S) :
    ∃ f, Rep (coords D J) 2 f ∧ f x ≠ 0 ∧ ∀ y ∈ (thetaSet D J ord reg).S, f y = 0 := by
  let T := frame D J
  let o := offset D J ord
  let V := fun z => coords D J (z+o)
  have e (z) : T.thetaForm (V z) = 0 ↔ z ∈ (thetaSet D J ord reg).S := by
    obtain ⟨c,n,b⟩ := coords_rep D J (z+o)
    have t := row_zero D J ord reg z 0 (v := 0) (by rw [map_zero];exact map_zero _)
    rw [sub_zero,Theta.axis_zero] at t
    rw [show V z = _ from b,T.linear.scale,T.theta_eval,mul_eq_zero,
      or_iff_right (pow_ne_zero _ n),pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0)]
    exact t
  obtain ⟨c,n,h⟩ := (coords_law D J).shift o x
  have r : Rep V 1 (fun z => T.thetaForm (V z)) := ⟨_,T.linear,fun _ => rfl⟩
  exact ⟨_,Maps.pull h r,mul_ne_zero (pow_ne_zero _ n) (mt (e x).mp hx),
    fun y m => by rw [(e y).mpr m,mul_zero]⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.coords_cut
