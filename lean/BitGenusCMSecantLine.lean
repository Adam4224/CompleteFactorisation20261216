module

public import BitGenusCMProjectionCentre
public import BitGenusCMPairDescent
public import BitGenusThetaRatio

@[expose] public section

/-! The actual double cover from the order-two theta pencil. Keep the
formula in the residue field available to the coordinate construction. -/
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

def residueEmbedding : Closure p →+* κ D.place.V :=
  let : CharP (κ D.place.V) p := characteristic D
  let : Algebra (ZMod p) (κ D.place.V) := ZMod.algebra _ p
  let : IsAlgClosed (κ D.place.V) := residue_closed _
  (IsAlgClosed.lift : Closure p →ₐ[ZMod p] κ D.place.V).toRingHom

def sec (t : A J) (x : (thetaSet D J ord reg).S) := paired D J ord t x.val

theorem sec_mem (t : A J) : sec D J ord reg t ∈ (onTheta D J ord reg).range :=
  ⟨⟨_,(sectionData D J).pair_mem (representative D J t)⟩,rfl⟩

theorem separates (x y : (thetaSet D J ord reg).S)
    (nx : x ≠ (thetaSet D J ord reg).flip x) (ny : ¬ (thetaSet D J ord reg).orbit x y) :
    let T := thetaSet D J ord reg
    let s := sec D J ord reg
    let q := Theta.project (s (T.sum (x,y))) (s (T.sum (x,x)))
    ∀ u v, q v = q u ↔ T.orbit u v := by
  let T := thetaSet D J ord reg
  obtain ⟨fin,dim⟩ := restrict_dim D J ord reg
  exact T.project_fibers _ dim x y nx ny (restrict_free D J ord reg x)
    _ (sec_mem D J ord reg) (fun t z => paired_zero D J ord reg t z.val)

theorem secant_line (x y : (thetaSet D J ord reg).S)
    (fx : F J x.val = x.val) (fy : F J y.val = y.val)
    (nx : x ≠ (thetaSet D J ord reg).flip x) (ny : ¬ (thetaSet D J ord reg).orbit x y) :
    let T := thetaSet D J ord reg
    let s := sec D J ord reg
    ∃ B : Line p (Closure p) (curve D J ord reg), ∃ c : κ D.place.V, c ≠ 0 ∧
      ∀ z, (B.q z).map (residueEmbedding D) =
        (Theta.project (s (T.sum (x,y))) (s (T.sum (x,x))) z).map (c * ·) := by
  let T := thetaSet D J ord reg
  let s := sec D J ord reg
  let C := curve D J ord reg
  let t := T.sum (x,y)
  let u := T.sum (x,x)
  have fixed : F J T.c = T.c := T.center_fixed (rational D J ord reg).stable
  have ft : F J t = t := by unfold t Theta.sum; rw [map_sub,map_add,fx,fy,fixed]
  have fu : F J u = u := by unfold u Theta.sum; rw [map_sub,map_add,fx,fixed]
  let : IsAlgClosed (κ D.place.V) := residue_closed _
  obtain ⟨k,hk,h⟩ := paired_F D J ord reg
  have cov (z : T.S) : ∃ l : κ D.place.V, l ≠ 0 ∧
      s t (C.F z) = l * k t * (s t z)^p ∧ s u (C.F z) = l * k u * (s u z)^p := by
    obtain ⟨l,hl,e⟩ := h z.val
    have a := e t
    have b := e u
    rw [ft] at a
    rw [fu] at b
    exact ⟨l,hl,a,b⟩
  obtain ⟨c,hc,hact⟩ := Theta.equivariant_ratio C.F (s t) (s u) (k t) (k u) (hk t) (hk u) cov
  have inj : Function.Injective (Option.map (fun z : κ D.place.V => c * z)) := by
    rintro (_|a) (_|b) <;> simp [mul_right_inj' hc]
  have fibers (z w : T.S) :
      (Theta.project (s t) (s u) w).map (c * ·) =
        (Theta.project (s t) (s u) z).map (c * ·) ↔ T.orbit z w :=
    inj.eq_iff.trans (separates D J ord reg x y nx ny z w)
  obtain ⟨B,hB⟩ := complete_line (D := C) (residueEmbedding D)
    (BitGenusTraceDynamics.every_periodic R ord (rational D J ord reg))
    (fun _ hn => BitGenusTraceDynamics.orbit_count R ord (rational D J ord reg) hn)
    _ fibers hact
  exact ⟨B,c,hc,hB⟩

theorem has_line : Nonempty (Line p (Closure p) (curve D J ord reg)) := by
  obtain ⟨x,y,fx,fy,nx,ny⟩ := anchors D J ord reg
  obtain ⟨B,_⟩ := secant_line D J ord reg x y fx fy nx ny
  exact ⟨B⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.has_line
