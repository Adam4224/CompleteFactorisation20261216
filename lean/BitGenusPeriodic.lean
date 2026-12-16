module

public import BitGenusDelignePolarization
public import BitGenusQuadraticPoints

@[expose] public section

/-! The periodic part of K/I. The ambient endomorphism may have a kernel
at p. Restricting to periodic points gives an automorphism without
discarding the entire p-primary subgroup. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPDeligneFrobenius LPPWeilFieldModel
open LPPWeilBox LPPWeilRootPairing BitGenusPowerIsometry BitGenusQuadraticPoints
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

section
variable {M : Type} [AddCommGroup M] (u : Module.End ℤ M)

theorem multiple {x : M} {n : ℕ} (h : (u^n) x = x) (k : ℕ) :
    (u^(n*k)) x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, h, ih]

def periodic : AddSubgroup M where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (u^n) x = x}
  zero_mem' := ⟨1, by decide, map_zero _⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    exact ⟨n*m, Nat.mul_pos hn hm, by
      rw [map_add, multiple u hx m, Nat.mul_comm, multiple u hy n]⟩
  neg_mem' := by
    rintro x ⟨n,hn,hx⟩
    exact ⟨n,hn, by rw [map_neg,hx]⟩

def act : periodic u →+ periodic u where
  toFun x := ⟨u x.val, by
    obtain ⟨n,hn,hx⟩ := x.property
    refine ⟨n,hn,?_⟩
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx]⟩
  map_zero' := Subtype.ext (map_zero u)
  map_add' x y := Subtype.ext (map_add u _ _)

theorem act_iterate (n : ℕ) (x : periodic u) :
    ((act u)^[n] x).val = (u^n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ← ih]
    rfl

theorem act_bijective : Function.Bijective (act u) := by
  constructor
  · intro x y he
    suffices x - y = 0 from sub_eq_zero.mp this
    have h : act u (x-y) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨_|n,hn,hx⟩ := (x-y).property
    · omega
    apply Subtype.ext
    rw [← act_iterate, Function.iterate_succ_apply,h,
      Function.iterate_fixed (map_zero (act u))] at hx
    exact hx.symm
  · intro x
    obtain ⟨_|n,hn,hx⟩ := x.property
    · omega
    refine ⟨(act u)^[n] x, Subtype.ext ?_⟩
    rw [← Function.iterate_succ_apply' (act u) n x, act_iterate, hx]

def automorphism : periodic u ≃+ periodic u := AddEquiv.ofBijective _ (act_bijective u)
end

open LPPQuarticRealSubfield
variable {p : ℕ} {a b : ℤ} (I : Pairs p a b)

abbrev ambient := CM p a b ⧸ I.1.ideal.restrictScalars ℤ
abbrev integral := frobeniusI p a b I.1.ideal

def ambientF : Module.End ℤ (ambient I) :=
  (I.1.ideal.restrictScalars ℤ).mapQ _ (LinearMap.mulLeft ℤ (rationalRoot p a b)) (by
    intro x hx
    change rationalRoot p a b * x ∈ I.1.ideal
    have h := coe_pow I.1 ⟨x,hx⟩ 1
    rw [pow_one,pow_one] at h
    rw [← h]
    exact Subtype.property _)

abbrev A := ↥(periodic (ambientF I))
def F : A I ≃+ A I := automorphism (ambientF I)

def residue (z : CM p a b) : ambient I := Submodule.Quotient.mk z

theorem residue_eq (x y : CM p a b) :
    residue I x = residue I y ↔ x - y ∈ I.1.ideal :=
  Submodule.Quotient.eq (I.1.ideal.restrictScalars ℤ)

theorem pow_residue (n : ℕ) (x : CM p a b) :
    (ambientF I ^ n) (residue I x) = residue I (rationalRoot p a b ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]
    rfl

theorem iterate_val (n : ℕ) (x : A I) :
    ((F I)^[n] x).val = (ambientF I ^ n) x.val :=
  act_iterate _ _ _

def denominator (p : ℕ) (a b : ℤ) (n : ℕ) := rationalRoot p a b ^ n - 1

theorem unit [Fact p.Prime] (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b)
    {n : ℕ} (hn : 0 < n) : IsUnit (denominator p a b n) := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let e := quarticEquiv R.large R.box R.regular
  let f : QuarticField p a b →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have ne : pi p a b ^ n ≠ 1 := by
    intro he
    apply LPPWeilPrimitive.powerNonreal Fact.out R.large R.box R.regular ord f hn
    rw [he]
    exact one_mem _
  have h := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map e
  rw [map_sub,map_pow,map_one,show e (pi p a b) = rationalRoot p a b from
    quarticEquivRoot R.large R.box R.regular] at h
  exact h


theorem residue_fixed (n : ℕ) (x : CM p a b) :
    (ambientF I ^ n) (residue I x) = residue I x ↔ denominator p a b n * x ∈ I.1.ideal := by
  rw [pow_residue, residue_eq, denominator, sub_mul, one_mul]

variable {n : ℕ} (hn : 0 < n) (d : IsUnit (denominator p a b n))

def divide (x : CM p a b) := (↑(d.unit⁻¹) : CM p a b) * x

theorem clear (x : CM p a b) : denominator p a b n * divide d x = x := by
  change (d.unit : CM p a b) * ((↑(d.unit⁻¹) : CM p a b) * x) = _
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem clear' (x : CM p a b) : divide d (denominator p a b n * x) = x := by
  change (↑(d.unit⁻¹) : CM p a b) * ((d.unit : CM p a b) * x) = _
  rw [← mul_assoc, Units.inv_mul, one_mul]

/-- A representative x maps to x/(πⁿ−1) modulo I. -/
def liftPoint : I.1.ideal →ₗ[ℤ] A I where
  toFun x := ⟨residue I (divide d x.val), n, hn,
    (residue_fixed I n _).mpr (by rw [clear]; exact x.property)⟩
  map_add' x y := by
    apply Subtype.ext
    change residue I (divide d (x.val + y.val)) = _
    rw [divide,mul_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    change residue I (divide d (c • x.val)) = _
    rw [divide,mul_smul_comm]
    rfl

theorem image (y : A I) :
    (F I)^[n] y = y ↔ ∃ x, liftPoint I hn d x = y := by
  rw [Subtype.ext_iff, iterate_val]
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) y.val
  change residue I z = y.val at hz
  rw [← hz,residue_fixed]
  constructor
  · intro h
    refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
    change residue I (divide d (denominator p a b n * z)) = y.val
    rw [clear',hz]
  · rintro ⟨x,hx⟩
    apply (residue_fixed I n z).mp
    rw [hz,← hx]
    exact (residue_fixed I n _).mpr (by rw [clear]; exact x.property)

theorem diff_coe (z : I.1.ideal) (m : ℕ) :
    (((integral I ^ m - 1) z : I.1.ideal) : CM p a b) = denominator p a b m * z.val := by
  change (((frobeniusI p a b I.1.ideal ^ m) z : I.1.ideal) : CM p a b) - z.val = _
  rw [coe_pow I.1,denominator,sub_mul,one_mul]

theorem kernel (x y : I.1.ideal) :
    liftPoint I hn d x = liftPoint I hn d y ↔ ∃ z, (integral I ^ n - 1) z = x - y := by
  rw [Subtype.ext_iff]
  change residue I (divide d x.val) = residue I (divide d y.val) ↔ _
  rw [residue_eq]
  constructor
  · intro h
    refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
    rw [diff_coe]
    change denominator p a b n * (divide d x.val - divide d y.val) = x.val - y.val
    rw [mul_sub,clear,clear]
  · rintro ⟨z,h⟩
    have eq : denominator p a b n * z.val = x.val - y.val :=
      (diff_coe I z n).symm.trans (congrArg Subtype.val h)
    rw [divide,divide,← mul_sub,← eq]
    change divide d (denominator p a b n * z.val) ∈ I.1.ideal
    rw [clear']
    exact z.property

theorem action (x : I.1.ideal) :
    F I (liftPoint I hn d x) = liftPoint I hn d (integral I x) := by
  apply Subtype.ext
  change residue I (rationalRoot p a b * divide d x.val) = residue I (divide d (integral I x).val)
  have h := coe_pow I.1 x 1
  rw [pow_one,pow_one] at h
  rw [show (integral I x).val = _ from h,divide,divide,mul_left_comm]

def presentation [Fact p.Prime] (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b) :
    Presentation I (F I) (fun y => - F I y) where
  j := liftPoint I (by decide : 0 < 2) (unit R ord (by decide))
  image := image I (by decide : 0 < 2) _
  kernel x y := by
    rw [kernel]
    simp only [sq,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,integral]
  action := action I _ _
  negative x := by rw [action, map_neg]
  square y := by rw [map_neg,neg_neg]


theorem lift_ker : LinearMap.ker (liftPoint I hn d) = LinearMap.range (integral I ^ n - 1) := by
  ext x
  rw [LinearMap.mem_ker, ← map_zero (liftPoint I hn d), kernel, sub_zero]
  rfl

/-- The fixed subgroup is the indicated range, with its additive structure. -/
theorem mem_range (y : A I) :
    y ∈ LinearMap.range (liftPoint I hn d) ↔ (F I)^[n] y = y :=
  (image I hn d y).symm

def divisionEquiv : (I.1.ideal ⧸ LinearMap.range (integral I ^ n - 1)) ≃ₗ[ℤ]
    LinearMap.range (liftPoint I hn d) :=
  (Submodule.quotEquivOfEq _ _ (lift_ker I hn d).symm).trans (liftPoint I hn d).quotKerEquivRange

include d in
theorem det_ne : (integral I ^ n - 1).ker = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro x y h
  have e := congrArg Subtype.val h
  rw [diff_coe,diff_coe] at e
  apply Subtype.ext
  simpa only [clear'] using congrArg (divide d) e

theorem card_fixed [Fact p.Prime] (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b)
    (m : ℕ) (hm : 0 < m) :
    Nat.card {y : A I // (F I)^[m] y = y} = (integral I ^ m - 1).det.natAbs := by
  let free := LPPInvertibleLattice.freeRankFour R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let : Module.Free ℤ I.1.ideal := free.1
  let : Module.Finite ℤ I.1.ideal := free.2.1
  have u := unit R ord hm
  have inj := LinearMap.ker_eq_bot.mp (det_ne I u)
  let e := LinearEquiv.ofInjective _ inj
  let f : ↥(LinearMap.range (liftPoint I hm u)) ≃ {y : A I // (F I)^[m] y = y} :=
    Equiv.subtypeEquivRight (mem_range I hm u)
  rw [← Nat.card_congr f, ← Nat.card_congr (divisionEquiv I hm u).toEquiv]
  exact (Submodule.natAbs_det_equiv _ e).symm

theorem finite_fixed [Fact p.Prime] (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b)
    (m : ℕ) (hm : 0 < m) : Finite {y : A I // (F I)^[m] y = y} := by
  have free := LPPInvertibleLattice.freeRankFour R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let : Module.Free ℤ I.1.ideal := free.1
  let : Module.Finite ℤ I.1.ideal := free.2.1
  refine (Nat.card_ne_zero.mp ?_).2
  rw [card_fixed I R ord m hm, Ne, Int.natAbs_eq_zero, LinearMap.det_eq_zero_iff_ker_ne_bot]
  exact not_not.mpr (det_ne I (unit R ord hm))

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.presentation
