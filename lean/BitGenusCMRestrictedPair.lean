module

public import BitGenusCMThetaCurve

@[expose] public section

/-! Restriction of the order-two theta sections to the actual periodic divisor. -/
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

abbrev thetaSet := (rational D J ord reg).divisor

def onTheta : (sectionData D J).space →ₗ[κ D.place.V] ((thetaSet D J ord reg).S → κ D.place.V) where
  toFun f x := f.val (representative D J (x.val + offset D J ord))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def paired (t x : A J) :=
  (sectionData D J).pair (representative D J t) (representative D J (x + offset D J ord))

theorem paired_zero (t x : A J) :
    paired D J ord t x = 0 ↔
      x + t ∈ (thetaSet D J ord reg).S ∨ x - t ∈ (thetaSet D J ord reg).S := by
  let L := surface D J
  let u := representative D J (x + offset D J ord)
  let v := representative D J t
  have plus : L.proj (u.val + v.val) = points D.choice J (x+t+offset D J ord) := by
    rw [map_add,rep_proj,rep_proj,← map_add,add_right_comm x]
  have minus : L.proj (u.val - v.val) = points D.choice J (x-t+offset D J ord) := by
    rw [map_sub,rep_proj,rep_proj,← map_sub,add_sub_right_comm]
  unfold paired
  rw [pair_comm]
  change (sectionData D J).value (u.val + v.val) * (sectionData D J).value (u.val - v.val) = 0 ↔ _
  rw [mul_eq_zero,← support_iff D J plus,← support_iff D J minus,thetaSet,support_eq]
  rfl

theorem restrict_dim :
    Module.Finite (κ D.place.V) (onTheta D J ord reg).range ∧
    finrank (κ D.place.V) (onTheta D J ord reg).range ≤ 3 := by
  let N := sectionData D J
  let : Module.Finite (κ D.place.V) N.space := (N.small (prime_two D)).1
  let f : N.space := ⟨N.pair 0,N.pair_mem 0⟩
  have ne : f ≠ 0 := by
    intro e
    exact kummer_nonzero D J 0 (congrArg Subtype.val e)
  have ker : f ∈ (onTheta D J ord reg).ker := by
    apply LinearMap.mem_ker.mpr
    funext x
    change N.pair 0 (representative D J (x.val + offset D J ord)) = 0
    have hx : x.val ∈ (rational D J ord reg).divisor.S := x.property
    have hx := (Set.ext_iff.mp (support_eq D J ord reg) x.val).mp hx
    have hz := (support_iff D J (rep_proj D J (x.val + offset D J ord))).mp hx
    rw [pair_comm,pair]
    change N.K _ 0 = 0
    unfold N
    rw [K_zero,hz,zero_pow (by decide)]
  have h := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨f,ker,ne⟩)
  have eq := (onTheta D J ord reg).finrank_range_add_finrank_ker
  have dim : finrank (κ D.place.V) (sectionData D J).space = 4 := dimension _ (prime_two D)
  have w := eq.trans dim
  refine ⟨inferInstance,?_⟩
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left h _).trans_eq w)

theorem restrict_free (x : (thetaSet D J ord reg).S) :
    ∃ f ∈ (onTheta D J ord reg).range, f x ≠ 0 := by
  obtain ⟨y,h⟩ := Function.ne_iff.mp (kummer_nonzero D J
    (representative D J (x.val + offset D J ord)))
  let f : (sectionData D J).space := ⟨_,(sectionData D J).pair_mem y⟩
  exact ⟨_,⟨f,rfl⟩,by change (sectionData D J).pair y _ ≠ 0; rw [pair_comm]; exact h⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.restrict_dim
