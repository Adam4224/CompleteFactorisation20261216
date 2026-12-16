module

public import BitGenusCMProjectiveGroup

@[expose] public section

/-! The projective group law for the theta coordinates. The diagonal recovery identities ensure there is no base locus. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)



open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

theorem quad_poly (i j : M) (t : Orbit) {A : Vec M O → Vec M O} (h : Map A) :
    Poly (fun z => L.quad i j t (A z)) := (h _).mul (h _)

theorem form_poly {A B : Vec M O → Vec M O} (hA : Map A) (hB : Map B) (i j : M) :
    Poly (fun z => T.form (A z) (B z) i j) := by
  unfold form
  refine Poly.sum (F := fun s z => ∑ t, T.coeff i j s t * L.quad i j s (A z) *
    L.quad i (-j) t (B z)) fun s => ?_
  exact Poly.sum (F := fun t z => T.coeff i j s t * L.quad i j s (A z) *
    L.quad i (-j) t (B z)) fun t => ((Poly.const _).mul
      (quad_poly _ _ _ hA)).mul (quad_poly _ _ _ hB)

def diagSum (c : Orbit → κ O) (X Y : Vec M O) :=
  ∑ t, c t * T.form X Y (-L.rep t) (-L.rep t)

theorem diag_poly (c : Orbit → κ O) {A B : Vec M O → Vec M O} (hA : Map A) (hB : Map B) :
    Poly (fun z => T.diagSum c (A z) (B z)) :=
  Poly.sum (F := fun t z => c t * T.form (A z) (B z) (-L.rep t) (-L.rep t))
    fun t => (Poly.const (c t)).mul (T.form_poly hA hB _ _)

theorem recover_cone {X Y : Vec M O} (hx : Cone N.coord X) (hy : Cone N.coord Y) (i j : M) :
    ∃ c, (X i)^2 * (Y j)^2 = T.diagSum c X Y := by
  obtain ⟨c,hc⟩ := T.recover i j
  refine ⟨c,hx _ _ (((Poly.coord i).pow 2).mul (Poly.const (Y j ^ 2)))
    (T.diag_poly c Map.id (Map.const Y)) fun a x => ?_⟩
  refine hy _ _ ((Poly.const _).mul ((Poly.coord j).pow 2))
    (T.diag_poly c (Map.const _) Map.id) fun b y => ?_
  simp only [diagSum,T.form_scale,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [mul_mul_mul_comm,hc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem complete (X Y : Point N.coord) :
    ∃ j, (fun i => T.form X.val Y.val i j) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp X.nonzero
  obtain ⟨j,hj⟩ := Function.ne_iff.mp Y.nonzero
  obtain ⟨c,h⟩ := T.recover_cone X.cone Y.cone i j
  by_contra! he
  have e (i j) : T.form X.val Y.val i j = 0 := congrFun (he j) i
  exact mul_ne_zero (pow_ne_zero 2 hi) (pow_ne_zero 2 hj)
    (h.trans (Finset.sum_eq_zero fun _ _ => by rw [e,mul_zero]))

def model : Model N.coord where
  ne := N.coord_ne T
  col j x y i := T.form x y i j
  poly h g j i := T.form_poly h g i j
  scale j a b X Y := funext fun i => T.form_scale a b X Y i j
  law j a b x y := by
    refine ⟨(a^2*b^2) * N.coord (x-y) j,?_⟩
    funext i
    rw [T.form_scale,T.form_eval,Pi.smul_apply,smul_eq_mul]; ring
  complete := T.complete
  rev X i := X (-i)
  polyRev _ := Poly.coord _
  flip a x := by funext i; rw [Pi.smul_apply,Pi.smul_apply,N.coord_neg]
  rev_ne X := by
    intro h
    apply X.nonzero
    funext i
    simpa using congrFun h (-i)

abbrev Surface := T.model.Carrier
def uniformize : Q L →+ T.Surface := T.model.param

end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.uniformize
