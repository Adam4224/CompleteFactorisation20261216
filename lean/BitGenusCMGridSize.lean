module

public import BitGenusCMGridRelation

@[expose] public section

/-! Division by arbitrary nonzero integers in the ambient rational quotient. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} (I : Pairs p a b)

def fraction (n : ℕ) : I.1.ideal →ₗ[ℤ] ambient I where
  toFun x := residue I ((n:ℚ)⁻¹ • x.val)
  map_add' x y := by
    change residue I ((n:ℚ)⁻¹ • (x.val+y.val)) = _
    rw [smul_add];rfl
  map_smul' c x := by
    change residue I ((n:ℚ)⁻¹ • (c • x.val)) = _
    rw [smul_comm];rfl

variable {n : ℕ} (hn : 0 < n)
include hn

theorem unfrac (z : CM p a b) : (n:ℚ)⁻¹ • (n • z) = z := by
  rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity)]

theorem frac_killed (x : I.1.ideal) : n • fraction I n x = 0 := by
  change residue I (n • ((n:ℚ)⁻¹ • x.val)) = 0
  rw [smul_comm,unfrac hn]
  exact (Submodule.Quotient.mk_eq_zero _).mpr x.property

theorem frac_onto (z : ambient I) (hz : n • z = 0) : ∃ x, fraction I n x = z := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) z
  have h : n • y ∈ I.1.ideal := (Submodule.Quotient.mk_eq_zero (I.1.ideal.restrictScalars ℤ)).mp hz
  refine ⟨⟨_,h⟩,?_⟩
  change residue I ((n:ℚ)⁻¹ • (n • y)) = _
  rw [unfrac hn];rfl

theorem frac_zero (x : I.1.ideal) :
    fraction I n x = 0 ↔ ∃ y : I.1.ideal, n • y = x := by
  constructor
  · intro e
    have h : (n:ℚ)⁻¹ • x.val ∈ I.1.ideal :=
      (Submodule.Quotient.mk_eq_zero (I.1.ideal.restrictScalars ℤ)).mp e
    refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
    change n • ((n:ℚ)⁻¹ • x.val) = x.val
    rw [smul_comm,unfrac hn]
  rintro ⟨y,rfl⟩
  rw [map_nsmul,frac_killed I hn]

theorem ambient_grid (R : Regular p a b) : Nat.card (Killed (ambient I) n) = n^4 := by
  let M : Module.End ℤ I.1.ideal := (n:ℤ) • LinearMap.id
  have ker : LinearMap.ker (fraction I n) = LinearMap.range M := by
    ext x
    rw [LinearMap.mem_ker,frac_zero I hn,LinearMap.mem_range]
    simp only [M,LinearMap.smul_apply,LinearMap.id_apply,natCast_zsmul]
  have im (z : ambient I) : z ∈ LinearMap.range (fraction I n) ↔ n • z = 0 := by
    constructor
    · rintro ⟨x,rfl⟩
      exact frac_killed I hn x
    exact frac_onto I hn z
  let e : ↥(LinearMap.range (fraction I n)) ≃ Killed (ambient I) n := Equiv.subtypeEquivRight im
  rw [← Nat.card_congr e,← Nat.card_congr (fraction I n).quotKerEquivRange.toEquiv,ker]
  have free := freeRankFour R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let : Module.Free ℤ I.1.ideal := free.1
  let : Module.Finite ℤ I.1.ideal := free.2.1
  have det : M.det = (n:ℤ)^4 := by
    unfold M
    rw [LinearMap.det_smul,LinearMap.det_id,free.2.2,mul_one]
  exact_mod_cast (BitGenusLatticeQuotient.index M (by rw [det];positivity)).trans det

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.ambient_grid
