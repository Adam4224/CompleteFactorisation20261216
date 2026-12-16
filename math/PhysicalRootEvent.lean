module

public import CoefficientPhaseLattice
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-! Astra 6.2. On an eligible rational point the affine support used
by the coefficient law is exactly the revealed root of the field polynomial. -/
noncomputable section
namespace PhysicalRootEvent
open PairGeometry CoefficientPhaseLattice BinaryCoefficientLaw
open scoped Classical

theorem residue {d : ℕ} (f : Form d) (a b s q : ℤ) (slopeHit : Rel q a (b*s)) :
    Rel q (value f a b) (b^d*value f s 1) := by
  have hh := valueRel f slopeHit (show Rel q b (b*1) by rw [mul_one];exact relSelf _ _)
  rwa [homogeneous] at hh

theorem difference {d : ℕ} (f f₀ : Form d) (a b s q : ℤ) (slopeHit : Rel q a (b*s))
    (unit : IsCoprime q b) :
    q∣value f a b-value f₀ a b ↔ q∣value f s 1-value f₀ s 1 := by
  obtain ⟨v,h⟩ := residue f _ _ _ _ slopeHit
  obtain ⟨v₀,h₀⟩ := residue f₀ _ _ _ _ slopeHit
  have rearr : value f a b-value f₀ a b=b^d*(value f s 1-value f₀ s 1)+q*(v-v₀) := by
    rw [h,h₀];ring
  rw [rearr,dvd_add_left (dvd_mul_right q (v-v₀))]
  exact ⟨fun dvd => (unit.pow_right : IsCoprime q (b^d)).dvd_of_dvd_mul_left dvd,
    fun dvd => dvd_mul_of_dvd_right dvd _⟩

theorem baseRoot (F h q z₀ z : ℤ) (hc : IsCoprime q h) (base : q∣F-h*z₀) :
    q∣z-z₀ ↔ q∣F-h*z := by
  have same : F-h*z=(F-h*z₀)+(-(h*(z-z₀))) := by ring
  rw [same,dvd_add_right base,dvd_neg]
  exact ⟨fun hh => dvd_mul_of_dvd_right hh _,hc.dvd_of_dvd_mul_left⟩

theorem revealed (g : Geometry) (n : ℕ) (r : Root g n) (s F h : ℤ)
    (slopeHit : Rel r.q g.a (g.b*s)) (bu : IsCoprime r.q g.b) (hu : IsCoprime r.q h)
    (root : r.q∣F-h*value (form (n+1) r.base) s 1) (c : Fin (n+2)→ℤ) :
    target g c∈allowed g n r ↔ r.q∣F-h*value (form (n+1) c) s 1 := by
  have hb : (g.b:ℚ)^(n+1)≠0 := pow_ne_zero _ (Int.cast_ne_zero.mpr g.hb)
  have phase : target g c∈allowed g n r ↔ r.q∣left g n c-left g n r.base := by
    rw [physicalTarget]
    constructor
    · rintro ⟨i,hi⟩
      have eq : left g n c=leftAt g n r i := by exact_mod_cast (div_left_inj' hb).mp hi
      refine ⟨i,?_⟩;rw [eq,leftAt];ring
    · rintro ⟨i,eq⟩
      have eq' : left g n c=leftAt g n r i := by change _=left g n r.base+r.q*i;linarith only [eq]
      exact ⟨i,by change (left g n c:ℚ)/_=(leftAt g n r i:ℚ)/_;rw [eq']⟩
  rw [phase,left,left,associated _ _ _ g.hb,associated _ _ _ g.hb,
    difference _ _ _ _ s _ slopeHit bu,baseRoot _ _ _ _ _ hu root]

end PhysicalRootEvent
#print axioms PhysicalRootEvent.revealed
