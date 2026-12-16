module

public import CharacterPhases
public import RationalProjection
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! Astra 6.2. Finite character calculation for denominator averaging
at a fixed marked residue, before sampling the large prime. -/
noncomputable section
namespace DenominatorOrthogonality
open CharacterPhases Finset Complex
open scoped BigOperators Classical ComplexConjugate
variable {q : ℕ} [NeZero q] {A B : Type*}

def transform (χ : Character q) (S : Finset A) (x : A→(ZMod q)ˣ) : ℂ :=
  ∑a∈S,χ ((x a):ZMod q)

def count (S : Finset A) (B₀ : Finset B) (x : A→(ZMod q)ˣ) (b : B→(ZMod q)ˣ) (u : (ZMod q)ˣ) : ℝ :=
  ∑a∈S,∑k∈B₀,if x a=u*b k then 1 else 0

def collisions (S : Finset B) (b : B→(ZMod q)ˣ) : ℝ :=
  ∑k∈S,∑l∈S,if b k=b l then 1 else 0

theorem conjEval (χ : Character q) (u : (ZMod q)ˣ) :
    conj (χ (u:ZMod q))=χ (↑u⁻¹:ZMod q) := by
  rw [map_units_inv,←Complex.inv_eq_conj (χ.unit_norm_eq_one u)]

theorem fourier (S : Finset A) (D : Finset B) (x : A→(ZMod q)ˣ) (b : B→(ZMod q)ˣ) (u : (ZMod q)ˣ) :
    (∑χ : Character q,χ (↑u⁻¹:ZMod q)*transform χ S x*conj (transform χ D b))=
      (q.totient:ℂ)*(count S D x b u:ℂ) := by
  let z (a : A) (k : B) : ZMod q := ↑((u*b k)⁻¹)*(x a:ZMod q)
  have expandTerm (χ : Character q) (a : A) (k : B) :
      χ (↑u⁻¹:ZMod q)*χ (x a:ZMod q)*conj (χ (b k:ZMod q))=χ (z a k) := by
    rw [conjEval,←map_mul,←map_mul]
    dsimp only [z];rw [mul_inv_rev,Units.val_mul];congr 1;ring
  have eq (a : A) (k : B) : z a k=1 ↔ x a=u*b k := by
    change (↑(((u*b k)⁻¹)*x a) : ZMod q)=1 ↔ _
    constructor
    · intro h
      have w : (u*b k)⁻¹*x a=1 := Units.ext h
      exact (inv_mul_eq_one.mp w).symm
    · intro h;rw [h];exact Units.inv_mul _
  have expand (χ : Character q) : χ (↑u⁻¹:ZMod q)*transform χ S x*conj (transform χ D b)=∑a∈S,∑k∈D,χ (z a k) := by
    unfold transform
    rw [map_sum,Finset.mul_sum (s:=S),sum_mul]
    simp only [mul_sum,expandTerm]
  simp only [expand]
  rw [sum_comm]
  simp only [show ∀a : A,(∑χ : Character q,∑k∈D,χ (z a k))=∑k∈D,∑χ : Character q,χ (z a k) from fun _ => sum_comm,
    orthogonal,numberCharacters,eq]
  simp only [count,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro k _
  by_cases e : x a=u*b k <;> simp [e]

theorem parseval (D : Finset B) (b : B→(ZMod q)ˣ) :
    (∑χ : Character q,‖transform χ D b‖^2)=(q.totient:ℝ)*collisions D b := by
  apply Complex.ofReal_injective
  have h := fourier D D b b 1
  simp only [inv_one,Units.val_one,map_one,one_mul] at h
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,←Complex.normSq_eq_norm_sq,
    ←Complex.mul_conj,count,one_mul,collisions] using h

theorem averaged (S : Finset A) (D : Finset B) (x : A→(ZMod q)ˣ) (b : B→(ZMod q)ˣ) (u : (ZMod q)ˣ)
    {E : ℝ} (ez : 0≤E) (non : ∀χ : Character q,χ≠1 → ‖transform χ S x‖≤E) :
    |count S D x b u-(S.card:ℝ)*D.card/q.totient|≤E*Real.sqrt (collisions D b) := by
  let T (χ : Character q) := χ (↑u⁻¹:ZMod q)*transform χ S x*conj (transform χ D b)
  let F := (univ : Finset (Character q)).erase 1
  let φ : ℝ := q.totient
  have ph : 0<φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have princ : T 1=(S.card:ℂ)*D.card := by simp [T,transform,MulChar.one_apply_coe]
  have major (χ : Character q) (hχ : χ∈F) : ‖T χ‖≤E*‖transform χ D b‖ := by
    dsimp only [T];rw [norm_mul,norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (non χ (mem_erase.mp hχ).1) (norm_nonneg _)
  have sq := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun χ : Character q => ‖transform χ D b‖)
  have zz : 0≤collisions D b := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> norm_num))
  have avg : (∑χ : Character q,‖transform χ D b‖)≤φ*Real.sqrt (collisions D b) := by
    rw [card_univ,numberCharacters,parseval] at sq
    nlinarith only [sq,Real.sq_sqrt zz, mul_nonneg ph.le (Real.sqrt_nonneg (collisions D b)),
      show φ^2*(Real.sqrt (collisions D b))^2=φ^2*collisions D b by rw [Real.sq_sqrt zz]]
  have rest := (norm_sum_le F T).trans (sum_le_sum major)
  rw [←mul_sum] at rest
  have full := sum_le_sum_of_subset_of_nonneg (erase_subset 1 univ) (fun χ _ _ => norm_nonneg (transform χ D b))
  have lhs : (∑χ∈F,T χ)=(q.totient:ℂ)*(count S D x b u:ℂ)-(S.card:ℂ)*D.card := by
    rw [←princ,←fourier];exact sum_erase_eq_sub (f:=T) (mem_univ _)
  rw [lhs] at rest
  have val : ‖(q.totient:ℂ)*(count S D x b u:ℂ)-(S.card:ℂ)*D.card‖=
      |φ*count S D x b u-(S.card:ℝ)*D.card| := by
    change ‖_‖=|((q.totient:ℝ)*count S D x b u-(S.card:ℝ)*D.card)|
    rw [←Real.norm_eq_abs,←Complex.norm_real]
    push_cast;rfl
  rw [val] at rest
  have scale : count S D x b u-(S.card:ℝ)*D.card/φ=(φ*count S D x b u-(S.card:ℝ)*D.card)/φ := by field_simp <;> ring
  change |_ - _/φ|≤_
  rw [scale,abs_div,abs_of_pos ph,div_le_iff₀ ph]
  apply rest.trans
  exact (mul_le_mul_of_nonneg_left (full.trans avg) ez).trans_eq (by ring)

end DenominatorOrthogonality
#print axioms DenominatorOrthogonality.parseval
#print axioms DenominatorOrthogonality.averaged
