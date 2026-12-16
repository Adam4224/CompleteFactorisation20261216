module

public import LiteralPublicSquare

@[expose] public section

/-! Astra 6.2. The literal Hensel loop constructs its own modulus by
squaring. Its bit size stays linear in the bit length of the chosen
height bound, including the last, potentially overshooting step. -/
namespace LiteralLiftWidth
open LiteralPublicOrder LiteralPublicRootLift LiteralPublicSquare
set_option maxHeartbeats 5300000
set_option maxRecDepth 14000

theorem modulus (low w c : Word) (n : ℕ) (z : ℤ×Word×Word) :
    (iterate low w c n z).1=z.1^(2^n : ℕ) := by
  induction n generalizing z with
  | zero => simp only [iterate,pow_zero,pow_one]
  | succ n ih =>
    rw [iterate,ih]
    change ((z.1)^2)^(2^n : ℕ)=z.1^(2^(n+1) : ℕ)
    rw [←pow_mul,pow_succ',Nat.mul_comm 2]

theorem next_power (n : ℕ) : 2^n.size≤2*n+1 := by
  by_cases h : 0<n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.size_pos.mpr h).ne')
    have lower : 2^k≤n := Nat.lt_size.mp (by omega)
    rw [hk,pow_succ']
    omega
  · have a : n=0 := by omega
    subst n
    decide

theorem modulus_width (low p w c y b : Word) {n : ℕ} (h : n≤rounds low p) :
    (iterate low w c n (2,y,b)).1.natAbs.size≤
      2*(bound low p+1).natAbs.size+2 := by
  rw [modulus,Int.natAbs_pow]
  change (2^(2^n)).size≤_
  rw [Nat.size_pow]
  have up : 2^n≤2^(rounds low p) := Nat.pow_le_pow_right (by decide) h
  have cap := next_power (bound low p+1).natAbs.size
  change 2^n≤2^((bound low p+1).natAbs.size.size) at up
  omega

theorem center_abs {q : ℤ} (pos : 0<q) (x : ℤ) : |HenselCertificate.center q x|≤q := by
  unfold HenselCertificate.center
  have nonneg := Int.emod_nonneg (x+q/2) pos.ne'
  have small := Int.emod_lt_of_pos (x+q/2) pos
  exact abs_le.mpr ⟨by omega,by omega⟩

end LiteralLiftWidth
set_option linter.hashCommand false in
#print axioms LiteralLiftWidth.modulus_width
