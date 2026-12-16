module

public import BitGenusCMScaledRank

@[expose] public section

/-! Quadratic growth of two systems of coordinates related by transport. -/
noncomputable section
namespace BitGenusCM.Periods
open Module Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
variable {M P : Type} [AddCommGroup M] [AddCommGroup P]
variable {L : Periods M} {S : Periods P} {O : ValuationSubring ℂ} {m n d : ℕ}
open Projective

variable {N : L.Normalized O} {N' : S.Normalized O} (T : N.Frame) (T' : N'.Frame)
variable {A : L.Transport S} {B : L.Transport L}

include T T' in
theorem Transport.Balanced.growth (h : A.Balanced B m n) (hm : 0 < m) :
    Growth (tensor N.coord (fun x => N'.coord (A.pt x))) := by
  refine ⟨256*(1+n)^2,fun d hd => ?_⟩
  rw [mul_assoc,← mul_pow]
  refine grade_capacity T hd ?_ (by omega)
  intro x
  obtain ⟨i,u⟩ := Function.ne_iff.mp (N.coord_ne T (B.pt x))
  obtain ⟨j,v⟩ := Function.ne_iff.mp (N'.coord_ne T' (A.pt x))
  refine ⟨fun y => N'.coord (A.pt y) j ^ (m-1) * N.coord (B.pt y) i ^ 2,
    mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u),?_⟩
  rintro ⟨k,l⟩
  have g := (N'.coord_grade T' l).mul ((N'.coord_grade T' j).pow (m-1))
  rw [show 4+4*(m-1) = 4*m by omega] at g
  have z := (N.coord_grade T k).mul (h.grade g ((N.coord_grade T i).pow 2))
  rw [show 4+4*n = 4*(1+n) by omega] at z
  convert z using 1
  funext y
  simp only [Pi.mul_apply,Pi.pow_apply,tensor]
  ring

end BitGenusCM.Periods

namespace BitGenusCM.Projective
open scoped Classical
variable {X Y I J K : Type} [Field K] {U : X → I → K} {V : Y → J → K}

theorem Capacity.reindex {d n : ℕ} (u : Capacity U d n) (a : Y → X) :
    Capacity (fun y => U (a y)) d n := by
  intro s hs
  refine u.indexed _ a ?_
  intro y hy
  obtain ⟨f,⟨P,r,e⟩,h,v⟩ := hs _ hy
  exact ⟨fun x => P (U x),⟨P,r,fun _ => rfl⟩,by rw [e] at h;exact h,fun z hz t => v _ hz (by rwa [e])⟩

theorem Growth.reindex [AddCommGroup X] [AddCommGroup Y] (u : Growth U) (a : Y → X)
    (b : Maps (fun y => U (a y)) V 1) : Growth V := by
  obtain ⟨c,h⟩ := u
  refine ⟨c,fun d hd => Capacity.of_maps ?_ b⟩
  rw [one_mul];exact (h d hd).reindex a

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Transport.Balanced.growth
