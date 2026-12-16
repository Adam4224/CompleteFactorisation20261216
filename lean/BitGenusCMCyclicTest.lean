module

public import BitGenusCMGridSpan

@[expose] public section

/-! Every map commuting with the same Frobenius iterate admits the
same one-point test at every dyadic level. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} (I : Pairs p a b)
open LPPNativeDeligne BitGenusCM.CM LPPWeilBox
variable (R : Regular p a b)
include R
variable (odd : Odd p)
include odd

def dyadic (r : ℕ) : I.1.ideal →+ A I where
  toFun x := ⟨fraction I (2^r) x,dyadic_periodic I R odd r _ (frac_killed I (by positivity) _)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem dyadic_iter (r n : ℕ) (x : I.1.ideal) :
    dyadic I R odd r ((integral I ^ n) x) = (F I)^[n] (dyadic I R odd r x) := by
  apply Subtype.ext
  rw [iterate_val]
  change residue I (((2^r:ℕ):ℚ)⁻¹ • ((integral I ^ n) x).val) =
    (ambientF I ^ n) (residue I (((2^r:ℕ):ℚ)⁻¹ • x.val))
  rw [integral,coe_pow,pow_residue,mul_smul_comm]

variable [Fact p.Prime] (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ,d^2 = deltaTwo p a b)
include ord reg

theorem cyclic_test (J : Pairs p a b) {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ ∀ r, ∃ x : Killed (A I) (2^r), ∀ f : A I →+ A J,
      (∀ z, f ((F I)^[n] z) = (F J)^[n] (f z)) → f x.val = 0 →
      ∀ y, (2^r:ℕ) • y = 0 → m • f y = 0 := by
  let q := latticeBasis R I 0
  let d := dyadic I R odd
  let S : AddSubgroup I.1.ideal := {
    carrier := {z | ∀ r, ∀ f : A I →+ A J,
      (∀ w, f ((F I)^[n] w) = (F J)^[n] (f w)) → f (d r q) = 0 → f (d r z) = 0}
    zero_mem' := fun _ _ _ _ => by rw [map_zero,map_zero]
    add_mem' := fun a b r f e t => by rw [map_add,map_add,a r f e t,b r f e t,zero_add]
    neg_mem' := fun a r f e t => by rw [map_neg,map_neg,a r f e t,neg_zero] }
  have step : ∀ x ∈ S, (integral I ^ n) x ∈ S := by
    intro x h r f e t
    unfold d
    rw [dyadic_iter,e,h r f e t,Function.iterate_fixed (map_zero (F J)) n]
  obtain ⟨m,hm,u⟩ := orbit_index I R ord reg hn S (fun _ _ _ t => t) step
  refine ⟨m,hm,fun r => ⟨⟨d r q,Subtype.ext (frac_killed I (by positivity) q)⟩,?_⟩⟩
  intro f e t y hy
  obtain ⟨z,hz⟩ := frac_onto I (show 0 < (2:ℕ)^r by positivity) y.val (congrArg Subtype.val hy)
  have eq : d r z = y := Subtype.ext hz
  have a := u z r f e t
  rwa [map_nsmul,eq,map_nsmul] at a
end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.cyclic_test
