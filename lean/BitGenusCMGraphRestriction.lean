module

public import BitGenusCMAmbientLaw

@[expose] public section

/-! Restricted sections give one simultaneous projective chart for the inverse map. -/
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

def rc (z : (thetaSet D J ord reg).S) :=
  (sectionData D J).coord (row D J ord z.val)

theorem rc_fwd : Maps (fun z : (thetaSet D J ord reg).S => coords D J z.val)
    (rc D J ord reg) 2 := by
  let o := offset D J ord
  let T := thetaSet D J ord reg
  choose c n e using fun x : T.S => coords_rep D J (x.val+o)
  intro x
  obtain ⟨a,b,h⟩ := ((coords_law D J).shift o).pre (fun z : T.S => z.val) x
  refine ⟨fun y => a y*c y,mul_ne_zero b (n x),fun i => ?_⟩
  simpa only [rc,row,e,Pi.smul_apply,smul_eq_mul,mul_assoc,o] using h i

theorem rc_bwd : Maps (rc D J ord reg)
    (fun z : (thetaSet D J ord reg).S => coords D J (z.val+offset D J ord)) 1 := by
  let o := offset D J ord
  let T := thetaSet D J ord reg
  choose c n e using fun x : T.S => coords_rep D J (x.val+o)
  intro x
  refine ⟨fun y => (c y)⁻¹,inv_ne_zero (n x),fun i => ?_⟩
  change Rep (rc D J ord reg) 1 (fun y => (c y)⁻¹ * coords D J (y.val+o) i)
  simp only [e,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (n _)]
  exact Rep.coord (rc D J ord reg) i

theorem rc_mem (f) : f ∈ spaceFour D J ord reg ↔ Rep (rc D J ord reg) 1 f := by
  constructor
  · rintro ⟨⟨g,⟨⟨h,⟨P,r,v⟩⟩,rfl⟩⟩,rfl⟩
    exact ⟨P,r,fun x => v (row D J ord x.val)⟩
  rintro ⟨P,r,v⟩
  let g := fun z => P ((sectionData D J).coord z)
  exact ⟨⟨_,⟨⟨g,P,r,fun _ => rfl⟩,rfl⟩⟩,(funext v).symm⟩

variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
variable {e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S}
namespace PeriodicIso
variable (u : PeriodicIso P Q)

theorem inv_rows : Maps (rc D J ord reg)
    (fun z => rc D I ord reg (u.e.symm z)) 1 := by
  obtain ⟨w,n,t⟩ := u.weighted
  intro x
  refine ⟨fun y => w (u.e.symm y),n _,fun i => ?_⟩
  obtain ⟨g,m,h⟩ := t _ ((rc_mem D I ord reg _).mpr (Rep.coord _ i))
  have e : g = fun y => w (u.e.symm y) * rc D I ord reg (u.e.symm y) i := by
    funext y
    simpa only [Equiv.apply_symm_apply] using h (u.e.symm y)
  exact (rc_mem D J ord reg _).mp (e ▸ m)

theorem diff (x y : (thetaSet D I ord reg).S) :
    u.iso (x.val-y.val) = (u.e x).val - (u.e y).val := by
  let T := thetaSet D I ord reg
  let S := thetaSet D J ord reg
  have v := u.pair x (T.flip y)
  rw [u.flip] at v
  change u.iso (x.val+(T.c-y.val)-T.c) = (u.e x).val+(S.c-(u.e y).val)-S.c at v
  rwa [show x.val+(T.c-y.val)-T.c = x.val-y.val by abel,
    show (u.e x).val+(S.c-(u.e y).val)-S.c = (u.e x).val-(u.e y).val by abel] at v

theorem inv_chart : Maps (fun z : (thetaSet D J ord reg).S => coords D J z.val)
    (fun z => coords D I (u.iso.symm z.val)) 4 := by
  let T := thetaSet D J ord reg
  obtain ⟨b,hb⟩ := T.infinite.nonempty
  let r : T.S := ⟨b,hb⟩
  let o := offset D I ord
  let t := u.iso.symm r.val - (u.e.symm r).val - o
  let v := fun x : T.S => (u.e.symm x).val + o
  have e (x : T.S) : v x+t = u.iso.symm x.val := by
    have h := u.diff (u.e.symm x) (u.e.symm r)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    have g := u.iso.symm_apply_eq.mpr h.symm
    rw [map_sub] at g
    unfold v t
    rw [show (u.e.symm x).val + o + (u.iso.symm r.val - (u.e.symm r).val - o) =
      (u.e.symm x).val - (u.e.symm r).val + u.iso.symm r.val by abel,← g,sub_add_cancel]
  have h := (((rc_fwd D J ord reg).trans u.inv_rows).trans
    ((rc_bwd D I ord reg).pre u.e.symm)).trans (((coords_law D I).shift t).pre v)
  simp only [e] at h
  exact h
end PeriodicIso
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.PeriodicIso.inv_chart
