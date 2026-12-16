module

public import BitGenusPeriodic

@[expose] public section

/-! Two-torsion of the periodic group. Half-lattice representatives
exhaust the ambient two-torsion. Verschiebung gives a left inverse to
Frobenius there, so all sixteen classes are periodic in odd characteristic. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

abbrev Two (G : Type) [AddCommGroup G] := {x : G // x+x=0}

variable {p : ℕ} {a b : ℤ} (I : Pairs p a b)

def halves (x : I.1.ideal) : ambient I := residue I ((2:ℚ)⁻¹ • x.val)

theorem halves_add (x y : I.1.ideal) : halves I (x+y) = halves I x + halves I y := by
  change residue I ((2:ℚ)⁻¹ • (x.val + y.val)) = _
  rw [smul_add]
  rfl

theorem halves_zero : halves I 0 = 0 := by
  change residue I ((2:ℚ)⁻¹ • (0 : CM p a b)) = _
  rw [smul_zero]
  rfl

theorem doubled (z : CM p a b) : (2:ℚ)⁻¹ • (z+z) = z := by
  rw [← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem halves_two (x : I.1.ideal) : halves I x + halves I x = 0 := by
  rw [← halves_add]
  change residue I ((2:ℚ)⁻¹ • (x.val + x.val)) = _
  rw [doubled]
  exact (Submodule.Quotient.mk_eq_zero _).mpr x.property

theorem halves_onto (z : ambient I) (hz : z + z = 0) : ∃ x, halves I x = z := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) z
  have h : y + y ∈ I.1.ideal := (Submodule.Quotient.mk_eq_zero (I.1.ideal.restrictScalars ℤ)).mp hz
  refine ⟨⟨_,h⟩,?_⟩
  change residue I ((2:ℚ)⁻¹ • (y+y)) = _
  rw [doubled]
  rfl

def twice : Module.End ℤ I.1.ideal := (2:ℤ) • LinearMap.id

theorem twice_apply (x : I.1.ideal) : twice I x = x + x := two_smul ℤ x

theorem halves_eq (x y : I.1.ideal) :
    halves I x = halves I y ↔ x-y ∈ LinearMap.range (twice I) := by
  rw [halves,halves,residue_eq,← smul_sub]
  constructor
  · intro h
    refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
    rw [twice_apply]
    change (2:ℚ)⁻¹ • (x.val - y.val) + (2:ℚ)⁻¹ • (x.val - y.val) = x.val - y.val
    rw [← smul_add,doubled]
  · rintro ⟨z,h⟩
    rw [twice_apply] at h
    change (2:ℚ)⁻¹ • (x-y).val ∈ I.1.ideal
    rw [← h]
    change (2:ℚ)⁻¹ • (z.val+z.val) ∈ I.1.ideal
    rw [doubled]
    exact z.property

def halfMap : I.1.ideal →ₗ[ℤ] ambient I :=
  AddMonoidHom.toIntLinearMap { toFun := halves I, map_zero' := halves_zero I, map_add' := halves_add I }

theorem ambient_size (R : Regular p a b) : Nat.card (Two (ambient I)) = 16 := by
  have ker : LinearMap.ker (halfMap I) = LinearMap.range (twice I) := by
    ext x
    rw [LinearMap.mem_ker]
    change halves I x = 0 ↔ _
    rw [← halves_zero I, halves_eq,sub_zero]
  have im (z : ambient I) : z ∈ LinearMap.range (halfMap I) ↔ z + z = 0 := by
    constructor
    · rintro ⟨x,rfl⟩
      exact halves_two I x
    · exact halves_onto I z
  let e : ↥(LinearMap.range (halfMap I)) ≃ Two (ambient I) := Equiv.subtypeEquivRight im
  rw [← Nat.card_congr e,← Nat.card_congr (halfMap I).quotKerEquivRange.toEquiv, ker]
  have free := LPPInvertibleLattice.freeRankFour R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let : Module.Free ℤ I.1.ideal := free.1
  let : Module.Finite ℤ I.1.ideal := free.2.1
  have det : (twice I).det = 16 := by
    rw [twice,LinearMap.det_smul,LinearMap.det_id,free.2.2]
    norm_num
  exact_mod_cast (BitGenusLatticeQuotient.index (twice I) (by rw [det]; decide)).trans det

theorem half_action (x : I.1.ideal) : ambientF I (halves I x) = halves I (integral I x) := by
  change residue I (rationalRoot p a b * ((2:ℚ)⁻¹ • x.val)) = _
  have h := coe_pow I.1 x 1
  rw [pow_one,pow_one] at h
  rw [halves,show (integral I x).val = _ from h,mul_smul_comm]

theorem two_periodic (R : Regular p a b) (odd : Odd p) (z : Two (ambient I)) :
    z.val ∈ periodic (ambientF I) := by
  let : Finite (Two (ambient I)) := (Nat.card_ne_zero.mp (by rw [ambient_size I R]; decide)).2
  let f : Two (ambient I) → Two (ambient I) := fun x => ⟨ambientF I x.val,by
    rw [← map_add,x.property,map_zero]⟩
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨i,hi⟩ := halves_onto I x.val x.property
    obtain ⟨j,hj⟩ := halves_onto I y.val y.property
    have h : ambientF I x.val = ambientF I y.val := congrArg Subtype.val eq
    rw [← hi,← hj,half_action,half_action,halves_eq] at h
    obtain ⟨k,hk⟩ := h
    have hv := congrArg (verschiebungI p a b I.1.ideal) hk
    rw [twice_apply,map_add,map_sub,integral,(frobeniusVerschiebung _ _ _ _ i).2,
      (frobeniusVerschiebung _ _ _ _ j).2, ← smul_sub (p:ℤ) i j] at hv
    obtain ⟨m,hm⟩ := (show Odd (p:ℤ) by exact_mod_cast odd)
    have step := hv.trans (congrArg (fun r : ℤ => r • (i-j)) hm)
    change _ = (2*m+1) • (i-j) at step
    rw [add_smul,one_smul,mul_smul,two_smul] at step
    apply Subtype.ext
    rw [← hi,← hj,halves_eq]
    refine ⟨verschiebungI p a b I.1.ideal k - m • (i-j),?_⟩
    rw [twice_apply,sub_add_sub_comm,step,add_sub_cancel_left]
  obtain ⟨n,hn,he⟩ := Function.mem_periodicPts.mp (inj.mem_periodicPts z)
  have sem : Function.Semiconj (fun x : Two (ambient I) => x.val) f (ambientF I) := fun _ => rfl
  refine ⟨n,hn,?_⟩
  rw [pow_apply_eq_iterate,← sem.iterate_right n z]
  exact congrArg Subtype.val he

theorem two_size (R : Regular p a b) (odd : Odd p) : Nat.card (Two (A I)) = 16 := by
  let e : Two (A I) ≃ Two (ambient I) := {
    toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
    invFun x := ⟨⟨x.val,two_periodic I R odd x⟩,Subtype.ext x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Nat.card_congr e).trans (ambient_size I R)

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.two_size
