module

public import BitGenusCMEscape

@[expose] public section

/-! A packing estimate on a finite division grid. A cyclic group of
good translates contributes an extra factor of 2^s to the count. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

variable {n : ℕ} {x : ℕ → V} (h₂ : O.valuation 2 = 1)

theorem parameters (n C : ℕ) :
    ∃ r s : ℕ, 0 < s ∧ 128 * C * 4^r < 4^s ∧ (den n s)^4 < (2^r)^4 * 2^s := by
  let b := 128*C + 1
  let r := n^4 * 2^(3*b)
  refine ⟨r,r+b,by unfold b; omega,?_,?_⟩
  · have le : 128*C < 4^b := calc
      _ < b := by unfold b; omega
      _ < 2^b := Nat.lt_two_pow_self
      _ ≤ 4^b := Nat.pow_le_pow_left (by decide) _
    rw [pow_add,mul_comm (128*C)]
    exact Nat.mul_lt_mul_of_pos_left le (by positivity)
  · have lt : n^4 * 2^(3*b) < 2^r := Nat.lt_two_pow_self
    calc
      (den n (r+b))^4 = n^4 * 2^(3*b) * (2^r)^4 * 2^b := by
        rw [den,pow_add,mul_comm 3 b,pow_mul]
        ring
      _ < 2^r * (2^r)^4 * 2^b := by gcongr
      _ = (2^r)^4 * 2^(r+b) := by rw [pow_add]; ring

include h₂
theorem cycle (h₁₆ : (16:κ O) ≠ 1) (j s : ℕ) (hs : 0 < s) :
    ∃ v, N.good v ∧ (2^(j+s):ℕ) • L.proj v = 0 ∧
      Function.Injective (fun i : Fin (2^s) => (2^j : ℕ) • (i.val • L.proj v)) := by
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨v,hv,zero,ne⟩ := N.high_order h₂ h₁₆ (j+s)
    refine ⟨v,hv,zero,?_⟩
    have e : addOrderOf ((2^j:ℕ) • L.proj v) = 2^(s+1) :=
      addOrderOf_eq_prime_pow (by rwa [← mul_smul,mul_comm,← pow_add])
        (by rwa [← mul_smul,mul_comm,← pow_add])
    intro i k eq
    dsimp only at eq
    rw [smul_comm,smul_comm (2^j:ℕ),nsmul_eq_nsmul_iff_modEq,e] at eq
    exact Fin.ext (eq.eq_of_lt_of_lt i.isLt k.isLt)

theorem sequence.pack {N : L.Normalized O} (h : N.sequence n x) (hn : 0 < n) (ev : Even n)
    (h₁₆ : (16:κ O) ≠ 1) {I : Type} [Fintype I] {s b : ℕ} (hs : 0 < s)
    (count : (den n s)^4 < Fintype.card I * 2^s) (lt : b*2 < 4^s)
    (j : ℕ) (Y : I → V) (kill : ∀ i, den n (j+s) • L.proj (Y i) = 0)
    (bound : ∀ i k, N.size (x (j+s)) ^ b ≤ N.size (Y i - Y k)) :
    ∃ i k, i ≠ k ∧ N.good (Y i - Y k) := by
  obtain ⟨v,hv,z,inj⟩ := N.cycle h₂ h₁₆ j s hs
  let P (a : I × Fin (2^s)) := (2^j:ℕ) • L.proj (Y a.1 + a.2.val • v)
  have kp (a) : den n s • P a = 0 := by
    unfold P
    rw [← mul_smul,show den n s * 2^j = den n (j+s) by rw [den,den,pow_add]; ring,
      map_add,map_nsmul,smul_add,kill,zero_add,smul_comm,den,mul_smul,z,smul_zero,smul_zero]
  let : NeZero (den n s) := ⟨(den_pos hn _).ne'⟩
  obtain ⟨⟨i,u⟩,⟨k,t⟩,ne,e⟩ := collision P kp (by rw [Fintype.card_prod,Fintype.card_fin]; exact count)
  have ik : i ≠ k := by
    rintro rfl
    simp only [P,map_add,map_nsmul,smul_add,add_right_inj] at e
    exact ne (Prod.ext rfl (inj e))
  let a := u.val • v - t.val • v
  let w := Y i - Y k + a
  have ha : a ∈ N.domain h₂ := (N.domain h₂).sub_mem
    ((N.domain h₂).nsmul_mem hv _) ((N.domain h₂).nsmul_mem hv _)
  have kz : den n j • L.proj w = 0 := by
    rw [show w = (Y i + u.val • v) - (Y k + t.val • v) by unfold w a; abel,
      den,map_sub,mul_smul,smul_sub,sub_eq_zero.mpr e,smul_zero]
  have r (l) : Y l ∈ L.rational := (L.rational_iff _).mpr ⟨_,den_pos hn _,kill l⟩
  change N.good a at ha
  have le := N.bound_sum h₂ (L.rational.sub_mem (r i) (r k)) ha.1
  rw [(N.size_one h₂ ha.1).mpr ha,one_pow,mul_one] at le
  have g : N.good w := h.close hn ev h₂ lt kz (by
    rw [pow_mul]
    exact (pow_le_pow_left₀ zero_le (bound i k) 2).trans le)
  have q := (N.domain h₂).sub_mem g ha
  exact ⟨i,k,ik,by unfold w at q; rwa [add_sub_cancel_right] at q⟩

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.sequence.pack
