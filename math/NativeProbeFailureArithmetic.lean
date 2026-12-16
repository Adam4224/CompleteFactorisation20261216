module

public import NativeProbePrintedBudget
public import Mathlib.Data.Nat.Size
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. A finite numerical compression of the literal probe
budget. The factorial contributes to the bound before the comparison to
the quadratic exponent of the fair-word exhaustion probabilities. -/
noncomputable section
namespace NativeProbeFailureArithmetic

open NativeProbePrintedBudget Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private theorem size_room (b : ℕ) (big : 2048≤b) : 16*b.size≤b := by
  have le : 9≤b.size := Nat.lt_size.mpr ((by decide : 2^8≤2048).trans big)
  have upper (m : ℕ) : 16*(m+9)≤2^(m+8) := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show m+1+8=m+8+1 by omega,pow_succ]
      omega
  have h := upper (b.size-9)
  rw [show b.size-9+9=b.size by omega,show b.size-9+8=b.size-1 by omega] at h
  exact h.trans (Nat.lt_size.mp (by omega))

theorem cap_le {b d T k : ℕ} (big : 2048≤b) (hd : d≤b) (hT : T≤b^10) (hk : k≤b^8) :
    proposalCap b d T k≤b^(b+93) := by
  have fact : d.factorial≤b^b := (Nat.factorial_le_pow d).trans
    ((Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right (by omega) hd))
  have T8 : T^8≤b^80 := (Nat.pow_le_pow_left hT _).trans_eq (by rw [←pow_mul])
  have capBits : 1+ProbeClassAllowance.bits (64*k)≤b^10 := by
    have le : Nat.log 2 (64*k)≤64*k := by
      by_cases h : 64*k=0
      · simp [h]
      · exact (Nat.log_lt_of_lt_pow h (Nat.lt_two_pow_self (n := _))).le
    have z : 2≤b^8 := (show 2≤b by omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤8))
    have b9 : 65*b^8≤b^9 := by rw [pow_succ,Nat.mul_comm 65]; exact Nat.mul_le_mul_left _ (by omega)
    have b910 : b^9≤b^10 := Nat.pow_le_pow_right (by omega : 0<b) (by decide)
    unfold ProbeClassAllowance.bits
    exact (show 1+(Nat.log 2 (64*k)+1)≤65*b^8 by omega).trans (b9.trans b910)
  calc
    _ ≤ b^2*b*b^b*b^80*b^10 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hd) fact) T8) capBits
    _ = _ := by rw [←pow_succ,←pow_add,←pow_add,←pow_add]; congr 1; omega

def x (b : ℕ) : ℝ := (7/9:ℝ)^(b^2)

theorem ideal_tail (b : ℕ) : Real.exp (-(15/32)*(b:ℝ)^2)≤x b := by
  have a := Real.add_one_le_exp (15/32:ℝ)
  have h : Real.exp (-(15/32:ℝ))≤7/9 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [a])
  have pow := pow_le_pow_left₀ (Real.exp_nonneg _) h (b^2)
  rw [←Real.exp_nat_mul] at pow
  unfold x
  push_cast at pow
  convert pow using 1
  congr 1
  ring

theorem scalars (b : ℕ) : (1/2:ℝ)^(b^2)≤x b :=
  pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ)≤7/9) _

private theorem one_over_128 {b : ℕ} (big : 2048≤b) :
    (b:ℝ)^(b+130)*x b≤1/128 := by
  let a := b^2/8
  let k := b^2/4
  have hsize := size_room b big
  have m : (b+130)*b.size≤a := by
    change _≤b^2/8
    apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    calc
      _ = (8*(b+130))*b.size := by ring
      _ ≤ (16*b)*b.size := Nat.mul_le_mul_right _ (by omega)
      _ ≤ b^2 := by rw [pow_two,show (16*b)*b.size=b*(16*b.size) by ring]; exact Nat.mul_le_mul_left _ hsize
  have natPrefactor : b^(b+130)≤2^a := by
    calc
      _ ≤ (2^b.size)^(b+130) := Nat.pow_le_pow_left (Nat.lt_size_self b).le _
      _ = 2^((b+130)*b.size) := by rw [←pow_mul,Nat.mul_comm b.size]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) m
  have prefactor : (b:ℝ)^(b+130)≤(2:ℝ)^a := by exact_mod_cast natPrefactor
  have rawSmall : x b≤(1/2:ℝ)^k := by
    calc
      _ ≤ (7/9:ℝ)^(4*k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [k]; omega)
      _ = ((7/9:ℝ)^4)^k := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have cube : 64≤b^2 := (by decide : 64≤8^2).trans (Nat.pow_le_pow_left (by omega) _)
  have powSmall : (1/2:ℝ)^k≤(1/2:ℝ)^(a+7) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [a,k]; omega)
  calc
    _ ≤ (2:ℝ)^a*(1/2:ℝ)^k := mul_le_mul prefactor rawSmall (by unfold x; positivity) (by positivity)
    _ ≤ (2:ℝ)^a*(1/2:ℝ)^(a+7) := mul_le_mul_of_nonneg_left powSmall (by positivity)
    _ = _ := by rw [pow_add,←mul_assoc,←mul_pow]; norm_num

theorem total {J : Type*} [Fintype J] {b : ℕ} (d T k : J→ℕ)
    (big : 2048≤b) (slots : Fintype.card J≤b+1)
    (hd : ∀j,d j≤b) (hT : ∀j,T j≤b^10) (hk : ∀j,k j≤b^8) :
    (∑ j, (1/(128*(b+1):ℝ)+(k j:ℝ)*Real.exp (-(15/32)*(b:ℝ)^2)+
      (k j:ℝ)*(proposalCap b (d j) (T j) (k j):ℝ)*
        ((d j:ℝ)*x b+((d j:ℝ)^2*(b:ℝ)^2+1)*(1/2:ℝ)^(b^2))))≤1/64 := by
  let B : ℝ := b
  have bb : 2048≤B := by dsimp only [B]; exact_mod_cast big
  have b0 : 0≤B := by dsimp only [B]; positivity
  have b1 : 1≤B := by linarith only [bb]
  have b2 : 2≤B := by linarith only [bb]
  have bx : 0≤x b := by unfold x; positivity
  have square : B+1≤B^2 := by nlinarith only [bb,mul_nonneg (show 0≤B-2 by linarith only [bb]) b0]
  have core (j : J) :
      ((k j:ℝ)*Real.exp (-(15/32)*(b:ℝ)^2))+
        (k j:ℝ)*(proposalCap b (d j) (T j) (k j):ℝ)*
          ((d j:ℝ)*x b+((d j:ℝ)^2*(b:ℝ)^2+1)*(1/2:ℝ)^(b^2)) ≤ B^(b+128)*x b := by
    have dl : (d j:ℝ)≤B := by dsimp only [B]; exact_mod_cast hd j
    have kl : (k j:ℝ)≤B^8 := by dsimp only [B]; exact_mod_cast hk j
    have pl : (proposalCap b (d j) (T j) (k j):ℝ)≤B^(b+93) := by
      dsimp only [B]
      exact_mod_cast cap_le big (hd j) (hT j) (hk j)
    have e1 := mul_le_mul kl (ideal_tail b) (Real.exp_nonneg _) (by positivity : 0≤B^8)
    have dSquare := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) dl 2) (sq_nonneg B)
    have growth : B+(B^2*B^2+1)≤B^5 := by
      have l : B+1≤B^4 := square.trans (pow_le_pow_right₀ b1 (by decide))
      have r : 2*B^4≤B^5 := by rw [pow_succ,mul_comm 2]; exact mul_le_mul_of_nonneg_left b2 (by positivity)
      nlinarith only [l,r]
    have mix : (d j:ℝ)*x b+((d j:ℝ)^2*(b:ℝ)^2+1)*(1/2:ℝ)^(b^2)≤B^5*x b := by
      calc
        _ ≤ B*x b+(B^2*B^2+1)*x b := add_le_add
          (mul_le_mul_of_nonneg_right dl bx)
          (mul_le_mul (add_le_add_left dSquare 1) (scalars b) (by positivity) (by positivity))
        _ = (B+(B^2*B^2+1))*x b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right growth bx
    have ex : B^8*B^(b+93)*B^5=B^(b+106) := by
      rw [←pow_add,←pow_add]; congr 1; omega
    calc
      _ ≤ B^8*x b + (B^8*B^(b+93))*(B^5*x b) := add_le_add e1
        (mul_le_mul (mul_le_mul kl pl (Nat.cast_nonneg _) (by positivity)) mix
          (by unfold x; positivity) (by positivity))
      _ = (B^8+B^(b+106))*x b := by rw [←ex]; ring
      _ ≤ (2*B^(b+106))*x b := by
        apply mul_le_mul_of_nonneg_right _ bx
        linarith only [pow_le_pow_right₀ b1 (show 8≤b+106 by omega)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ bx
        have m : 2*B^(b+106)≤B^(b+107) := by
          rw [show b+107=(b+106)+1 by omega,pow_succ,mul_comm 2]
          exact mul_le_mul_of_nonneg_left b2 (by positivity)
        exact m.trans (pow_le_pow_right₀ b1 (by omega))
  have cs : (Fintype.card J:ℝ)≤B+1 := by dsimp only [B]; exact_mod_cast slots
  have c₀ : 0≤(1/(128*(B+1)):ℝ) := by positivity
  have cprice : (Fintype.card J:ℝ)*(1/(128*(B+1)))≤1/128 := by
    calc
      _ ≤ (B+1)*(1/(128*(B+1))) := mul_le_mul_of_nonneg_right cs c₀
      _ = _ := by field_simp <;> ring
  have tail : (Fintype.card J:ℝ)*(B^(b+128)*x b)≤1/128 := by
    calc
      _ ≤ B^2*(B^(b+128)*x b) := mul_le_mul_of_nonneg_right (cs.trans square) (by positivity)
      _ = B^(b+130)*x b := by rw [←mul_assoc,←pow_add,show 2+(b+128)=b+130 by omega]
      _ ≤ _ := one_over_128 big
  calc
    _ ≤ ∑ _ : J, (1/(128*(B+1))+B^(b+128)*x b) := by
      apply sum_le_sum
      intro j _
      have h := add_le_add_right (core j) (1/(128*(B+1)))
      simpa only [add_assoc] using h
    _ = (Fintype.card J:ℝ)*(1/(128*(B+1)))+(Fintype.card J:ℝ)*(B^(b+128)*x b) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_add]
    _ ≤ 1/128+1/128 := add_le_add cprice tail
    _ = _ := by norm_num

end NativeProbeFailureArithmetic
