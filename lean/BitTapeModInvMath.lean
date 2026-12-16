module

public import BitTapeModSub
public import NativePrimeInstructionClock

@[expose] public section

/-! Extended Euclidean coefficients stay reduced modulo the original
modulus. Their mathematical invariant gives the unit inverse. -/
namespace BitTape.Mod.Inv
open NativePrimeInstructionClock (gcdMeter gcd_value)

def next {N : ℕ} (a b : ℕ) (u v : ZMod N) := v-((b/a:ℕ):ZMod N)*u

def coeff {N : ℕ} (a b : ℕ) (u v : ZMod N) : ZMod N :=
  if _zero : a=0 then v else coeff (b%a) a (next a b u v) u
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero _zero)

private theorem mod_eq (N a b : ℕ) :
    ((b%a:ℕ):ZMod N) = (b:ZMod N)-((b/a:ℕ):ZMod N)*(a:ZMod N) := by
  apply eq_sub_iff_add_eq.mpr
  rw [←Nat.cast_mul,←Nat.cast_add,mul_comm (b/a),Nat.mod_add_div]

theorem coeff_relation {N : ℕ} (z : ZMod N) (a b : ℕ) (u v : ZMod N)
    (hu : z*u=(a:ZMod N)) (hv : z*v=(b:ZMod N)) :
    z*coeff a b u v = ((gcdMeter a b).1:ZMod N) := by
  induction a using Nat.strong_induction_on generalizing b u v with
  | ind a ih =>
    by_cases zero : a=0
    · rw [coeff,dite_eq_left zero,gcdMeter,dite_eq_left zero]
      exact hv
    · have pos := Nat.pos_of_ne_zero zero
      have rel : z*next a b u v = ((b%a:ℕ):ZMod N) := by
        rw [next,mul_sub,mul_left_comm z _ u,hu,hv,mod_eq]
      rw [coeff,dite_eq_right zero,gcdMeter,dite_eq_right zero]
      exact ih (b%a) (Nat.mod_lt _ pos) a _ _ rel hu

theorem coeff_inverse (N a : ℕ) (unit : a.gcd N=1) :
    coeff a N (1:ZMod N) 0 = (a:ZMod N)⁻¹ := by
  have h := coeff_relation (a:ZMod N) a N 1 0 (mul_one _) (by simp)
  rw [gcd_value,unit,Nat.cast_one] at h
  exact (ZMod.inv_eq_of_mul_eq_one N (a:ZMod N) (coeff a N 1 0) h).symm

theorem product_residue {N : ℕ} [NeZero N] (a : ℕ) (u : ZMod N) :
    (a*u.val)%N = (((a:ZMod N)*u):ZMod N).val := by
  rw [←ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]

end BitTape.Mod.Inv
