module

public import BitGenusCMChain

@[expose] public section

/-! Extremal values off the domain on increasingly fine division grids. -/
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

variable {n : ℕ}
def den (n m : ℕ) : ℕ := n * 2^m

theorem den_pos (hn : 0 < n) (m : ℕ) : 0 < den n m := by unfold den; positivity
theorem den_succ (n m : ℕ) : den n (m+1) = den n m * 2 := by rw [den,den,pow_succ,mul_assoc]

structure Extremal (n : ℕ) (x : V) : Prop where
  killed : n • L.proj x = 0
  bad : N.size x < 1
  maximal : ∀ y, n • L.proj y = 0 → N.size y < 1 → N.size y ≤ N.size x

theorem extreme {x : V} (hn : 0 < n) (hx : n • L.proj x = 0) (bad : N.size x < 1) :
    ∃ y, N.Extremal n y := by
  let d := L.division_finite hn
  let f (u : L.Torus) := N.size (L.lift u)
  let s := d.toFinset.filter (fun u => f u < 1)
  have eq (z) (hz : n • L.proj z = 0) : N.size z = f (L.proj z) :=
    N.size_eq ((L.rational_iff _).mpr ⟨n,hn,hz⟩) (L.proj_lift _).symm
  have mem (z) (hz : n • L.proj z = 0) (b : N.size z < 1) : L.proj z ∈ s :=
    Finset.mem_filter.mpr ⟨d.mem_toFinset.mpr hz,(eq z hz).symm.trans_lt b⟩
  obtain ⟨u,hu,le⟩ := Finset.exists_max_image s f ⟨_,mem x hx bad⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hu
  exact ⟨L.lift u,by rw [proj_lift]; exact d.mem_toFinset.mp h₁,h₂,
    fun z hz b => (eq z hz).le.trans (le _ (mem z hz b))⟩

def sequence (N : L.Normalized O) (n : ℕ) (x : ℕ → V) : Prop :=
  ∀ m, N.Extremal (den n m) (x m)

theorem start {v : V} (hv : v ∈ L.rational) (bad : N.size v < 1) :
    ∃ (n : ℕ) (x : ℕ → V), 0 < n ∧ Even n ∧ N.sequence n x := by
  obtain ⟨k,hk,e⟩ := (L.rational_iff _).mp hv
  have pos := Nat.mul_pos (show 0 < 2 by decide) hk
  have a (m : ℕ) : den (2*k) m • L.proj v = 0 := by
    rw [den,mul_comm,mul_smul,mul_smul,e,smul_zero,smul_zero]
  choose x h using fun m => N.extreme (den_pos pos m) (a m) bad
  exact ⟨2*k,x,pos,⟨k,two_mul _⟩,h⟩

theorem strict_power {a : O.ValueGroup} (ha : 0 < a) (lt : a < 1) {m n : ℕ} (e : m < n) :
    a ^ n < a ^ m := by
  apply strictAnti_nat_of_succ_lt _ e
  intro i
  rw [pow_succ]
  exact (mul_lt_mul_of_pos_left lt (pow_pos ha i)).trans_eq (mul_one _)

namespace sequence
variable {N} {x : ℕ → V} (h : N.sequence n x) (hn : 0 < n)
include h hn

theorem rat (i : ℕ) : x i ∈ L.rational :=
  (L.rational_iff _).mpr ⟨_,den_pos hn i,(h i).killed⟩

variable (ev : Even n) (h₂ : O.valuation 2 = 1)
include ev h₂

theorem step (i : ℕ) : N.size (x i) ≤ N.size (x (i+1)) ^ 4 := by
  obtain ⟨y,b,hy,e,le⟩ := N.halve h₂ (h.rat hn i)
  have kill : den n (i+1) • L.proj y = 0 := by
    rw [den_succ,mul_smul,← map_nsmul,two_smul,e,map_add,smul_add,(h i).killed,zero_add]
    obtain ⟨k,hk⟩ := even_iff_two_dvd.mp ev
    rw [den,hk,mul_assoc,mul_comm 2,mul_smul,L.half_period,smul_zero]
  have bad : N.size y < 1 := by
    by_contra! good
    have p := N.bound_double h₂ hy
    rw [e,N.size_shift (h.rat hn i)] at p
    exact (h i).bad.not_ge ((one_le_pow₀ good).trans p)
  exact le.trans (pow_le_pow_left₀ zero_le ((h (i+1)).maximal _ kill bad) _)

theorem gap (i s : ℕ) : N.size (x i) ≤ N.size (x (i+s)) ^ (4^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    refine ih.trans ?_
    rw [pow_succ',pow_mul,← Nat.add_assoc]
    exact pow_le_pow_left₀ zero_le (h.step hn ev h₂ _) _

theorem close {i s b : ℕ} (lt : b < 4^s) {z : V} (kz : den n i • L.proj z = 0)
    (le : N.size (x (i+s)) ^ b ≤ N.size z) : N.good z := by
  have r := (L.rational_iff _).mpr ⟨_,den_pos hn i,kz⟩
  apply (N.size_one h₂ r).mp
  exact le_antisymm (N.size_le h₂ r) (not_lt.mp fun bad =>
    (strict_power (N.positive h₂ (h.rat hn _)) (h (i+s)).bad lt).not_ge
      (le.trans (((h i).maximal z kz bad).trans (h.gap hn ev h₂ i s))))

theorem distinct {i j : ℕ} (lt : i < j) : ¬ N.good (x i-x j) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have l : 2 < 4^s := by
    have : 1 ≤ s := by omega
    exact lt_of_lt_of_le (by decide : 2 < 4^1) (Nat.pow_le_pow_right (by decide) this)
  intro g
  have e := N.bound_sum h₂ g.1 (h.rat hn (i+s))
  rw [(N.size_one h₂ g.1).mpr g,one_pow,one_mul,sub_add_cancel] at e
  exact (strict_power (N.positive h₂ (h.rat hn _)) (h (i+s)).bad l).not_ge
    (e.trans (h.gap hn ev h₂ i s))

end sequence
end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.sequence.distinct
