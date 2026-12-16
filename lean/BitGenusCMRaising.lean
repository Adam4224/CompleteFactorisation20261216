module

public import BitGenusCMInduced

@[expose] public section

/-! A level-two anchor turns the corrected derivative into a graded derivation raising the level by two. -/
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


theorem Entire.scale (h : Entire F) (a : ℂ) : Entire (fun z => a * F z) :=
  ⟨continuous_const.mul h.continuous,fun g hg => (h.line g hg).const_mul a⟩

def raiseBy (n : ℕ) (v : V) (P F : V → ℂ) (z : V) :=
  2 * D n F v z * P z - n * F z * D 2 P v z

theorem Degree.raiseBy (h : Degree n F) {P : V → ℂ} (g : Degree 2 P) (v : V) :
    Degree (n+2) (Periods.raiseBy n v P F) := by
  have e (z) : weighted (n+2) (Periods.raiseBy n v P F) z =
      2 * dir (weighted n F) v z * weighted 2 P z -
        n * weighted n F z * dir (weighted 2 P) v z := by
    rw [weighted,pow_add,Periods.raiseBy]
    have a := h.connection v z
    have b := g.connection v z
    rw [Nat.cast_ofNat] at b
    unfold weighted at a b ⊢
    linear_combination 2 * weight z ^ 2 * P z * a - n * weight z ^ n * F z * b
  rw [Degree,funext e]
  exact (((Entire.direction h v).scale _).mul g).sub ((Entire.scale h _).mul (Entire.direction g v))

namespace Direction
variable (U : Direction N)

theorem raise_eq (n : ℕ) (P F : V → ℂ) (z : V) :
    raiseBy n U.v P F z = 2 * N.δ n F U.v z * P z - n * F z * N.δ 2 P U.v z := by
  rw [raiseBy,δ,δ,Nat.cast_ofNat]
  ring

theorem raised (hn : Even n) (h : L.Level O n F) (u : L.Level O 2 G) :
    L.Level O (n+2) (raiseBy n U.v G F) := by
  refine ⟨h.hol.raiseBy u.hol U.v,fun b z => ?_,fun z hz => ?_⟩
  · rw [raiseBy,raiseBy,h.law.differential h.hol,u.law.differential u.hol,h.law,u.law,pow_add]
    ring
  · rw [U.raise_eq]
    exact O.valuation.map_sub_le
      (val_mul (val_mul U.frame.two.le (U.bounded hn h _ hz)) (u.bound _ hz))
      (val_mul (val_mul (val_nat O n) (h.bound _ hz)) (U.bounded (by decide) u _ hz))

def step (P : Fn L O) (n : ℕ) : Fn L O →ₗ[κ O] Fn L O where
  toFun f := 2 * U.op n f * P - n * f * U.op 2 P
  map_add' f g := by rw [map_add]; ring
  map_smul' c f := by
    rw [map_smul, RingHom.id_apply]
    funext x
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem step_grade (h : L.Grade O n f) (u : L.Grade O 2 g) :
    L.Grade O (n+2) (U.step g n f) := by
  obtain ⟨hn,F,h,rfl⟩ := h
  obtain ⟨hm,G,u,rfl⟩ := u
  refine ⟨hn.add hm,_,U.raised hn h u,?_⟩
  change _ = 2 * U.op n _ * _ - (n:Fn L O) * _ * U.op 2 _
  rw [U.apply hn h,U.apply hm u]
  funext x
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.ofNat_apply,Pi.natCast_apply,image,U.raise_eq]
  have a := U.bounded hn h _ x.property
  have b := U.bounded hm u _ x.property
  have c := h.bound _ x.property
  have d := u.bound _ x.property
  have t := U.frame.two.le
  have two : red O 2 = 2 := by simpa using red_nat O 2
  rw [red_sub (val_mul (val_mul t a) d) (val_mul (val_mul (val_nat O n) c) b),
    red_mul (val_mul t a) d,red_mul (val_mul (val_nat O n) c) b,red_mul t a,
    red_mul (val_nat O n) c,red_nat,two]
end Direction

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Direction.step_grade
