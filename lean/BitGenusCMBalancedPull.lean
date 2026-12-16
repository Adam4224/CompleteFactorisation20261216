module

public import BitGenusCMQuadraticGrowth

@[expose] public section

/-! A pair of complex linear maps can pull back theta sections jointly
when the weighted sum of the two Hermitian forms is a multiple of the original. -/
noncomputable section
namespace BitGenusCM.Periods
open Module Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
variable {M P : Type} [AddCommGroup M] [AddCommGroup P]
variable {L : Periods M} {S : Periods P} {O : ValuationSubring ℂ} {m n d : ℕ}

structure Transport (L : Periods M) (S : Periods P) where
  lin : Module.End ℂ V
  per : ∀ a, ∃ b, lin (L.ι a) = S.ι b

namespace Transport
variable (A : Transport L S) (B : Transport L L)

theorem rational {z : V} (h : z ∈ L.rational) : A.lin z ∈ S.rational := by
  obtain ⟨i,hi,e⟩ := (L.rational_iff _).mp h
  rw [← map_nsmul,L.proj_zero] at e
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := A.per a
  exact (S.rational_iff _).mpr ⟨i,hi,by rw [← map_nsmul,← map_nsmul,← ha,hb,proj_period]⟩

def pt (z : Q L) : Q S := ⟨_,A.rational z.property⟩

def Balanced (m n : ℕ) := ∀ x y : V,
    (m:ℂ) * inner ℂ (A.lin x) (A.lin y) + 2 * inner ℂ (B.lin x) (B.lin y) = n * inner ℂ x y

variable {A B}
theorem Balanced.phase_eq (h : A.Balanced B m n) (x y : V) :
    phase (A.lin x) (A.lin y) ^ m * phase (B.lin x) (B.lin y) ^ 2 = phase x y ^ n := by
  simp only [phase_formula,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination ((Real.pi:ℂ)/2) * h x y - ((Real.pi:ℂ)/2) * h y x

theorem Balanced.weight_eq (h : A.Balanced B m n) (x : V) :
    weight (A.lin x) ^ m * weight (B.lin x) ^ 2 = weight x ^ n := by
  simp only [weight,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination ((Real.pi:ℂ)/2) * h x x

theorem Balanced.product (h : A.Balanced B m n) {F G : V → ℂ}
    (f : S.Level O (4*m) F) (g : L.Level O (4*2) G) :
    L.Level O (4*n) (fun x => F (A.lin x) * G (B.lin x)) := by
  refine ⟨?_,?_,fun z hz => val_mul (f.bound _ (A.rational hz)) (g.bound _ (B.rational hz))⟩
  · have e : weighted (4*n) (fun x => F (A.lin x) * G (B.lin x)) =
        fun x => weighted (4*m) F (A.lin x) * weighted (4*2) G (B.lin x) := by
      funext x
      rw [weighted,weighted,weighted,mul_comm 4 n,pow_mul,← h.weight_eq,mul_pow,
        mul_comm 4 m,pow_mul _ m,mul_comm 4 2,pow_mul _ 2]
      ring
    rw [Degree,e]
    exact (Entire.comp f.hol (LinearMap.toContinuousLinearMap A.lin).differentiable).mul
      (Entire.comp g.hol (LinearMap.toContinuousLinearMap B.lin).differentiable)
  intro a z
  obtain ⟨b,hb⟩ := A.per a
  obtain ⟨c,hc⟩ := B.per a
  dsimp only
  rw [map_add,map_add,hb,hc,f.law,g.law,← hb,← hc,mul_comm 4 n,pow_mul _ n,← h.phase_eq,
    mul_pow,mul_comm 4 m,pow_mul _ m,mul_comm 4 2,pow_mul _ 2]
  ring

theorem Balanced.grade (h : A.Balanced B m n) {f : Fn S O} {g : Fn L O}
    (u : S.Grade O (4*m) f) (v : L.Grade O (4*2) g) :
    L.Grade O (4*n) (fun x => f (A.pt x) * g (B.pt x)) := by
  obtain ⟨_,F,r,rfl⟩ := u
  obtain ⟨_,G,s,rfl⟩ := v
  exact ⟨(by decide : Even 4).mul_right _,_,h.product r s,funext fun x =>
    red_mul (r.bound _ (A.rational x.property)) (s.bound _ (B.rational x.property))⟩

end Transport
end BitGenusCM.Periods
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Transport.Balanced.grade
