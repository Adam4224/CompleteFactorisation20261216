module

public import LPPGeometryTransfer

@[expose] public section

/-! Astra 6.2. A finite list of the orders of diagonal quintics. -/
noncomputable section
open scoped Polynomial
namespace BitGenusPlaneDiagonal
open Polynomial CantorPointCountField CantorRawQuinticOrbit
open CantorRawQuinticMass CantorRawQuinticFibre

variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)]

def generator (p : ℕ) [Fact p.Prime] [NeZero p] : (Base p)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (Base p)ˣ))

private theorem generator_powers (x : (Base p)ˣ) : ∃ n : ℕ, generator p ^ n = x :=
  mem_powers_iff_mem_zpowers.mpr (Classical.choose_spec (IsCyclic.exists_generator (α := (Base p)ˣ)) x)

def diagonal (A B : Base p) : (Base p)[X] := C A * X^5 + C B

def representative (p : ℕ) [Fact p.Prime] [NeZero p]
    (k : Fin 2 × Fin 5) : (Base p)[X] :=
  diagonal (((generator p : Base p) ^ (k.1.val + k.2.val))) ((generator p : Base p) ^ k.1.val)

def orders (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] : Finset ℕ :=
  Finset.univ.image (fun k : Fin 2 × Fin 5 => GuardedCantorPopulation.orderOf (representative p k))

theorem orders_card (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] : (orders p).card ≤ 10 := by
  unfold orders
  exact Finset.card_image_le.trans (by simp)

private theorem normalize_power {K : Type*} [Field K] (g : Kˣ) (k n : ℕ) :
    ((↑((g ^ (n / k))⁻¹) : K)^k) * (g:K)^n = (g:K)^(n % k) := by
  have eq : (g ^ (n / k))⁻¹ ^ k * g ^ n = g ^ (n % k) := by
    have split : g ^ n = (g ^ (n/k)) ^ k * g ^ (n%k) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm (n/k) k, Nat.div_add_mod]
    rw [split, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]
  exact congrArg (fun a : Kˣ => (a:K)) eq

private theorem move_diagonal {A B : Base p} (m : Move (Base p)) (offset : m.2.2 = 0) :
    transform m (diagonal A B) =
      diagonal ((m.1:Base p)^2 * A * (m.2.1:Base p)^5) ((m.1:Base p)^2 * B) := by
  simp only [diagonal, transform, linear, offset, map_zero, add_zero, add_comp, mul_comp,
    pow_comp, C_comp, X_comp, mul_pow, ← map_pow, mul_add]
  rw [← map_mul, ← mul_assoc, ← map_mul]
  congr 1
  rw [← mul_assoc, ← map_mul]

theorem diagonal_mem {A B : Base p} (h : 8100 ≤ p) (ha : A ≠ 0) (hb : B ≠ 0)
    (sf : Squarefree (diagonal A B)) (nd : (diagonal A B).natDegree = 5) :
    GuardedCantorPopulation.orderOf (diagonal A B) ∈ orders p := by
  let uB := Units.mk0 B hb
  let uQ := Units.mk0 (A/B) (div_ne_zero ha hb)
  obtain ⟨n,hn⟩ := generator_powers uB
  obtain ⟨j,hj⟩ := generator_powers uQ
  let i : Fin 2 := ⟨n%2, Nat.mod_lt _ (by decide)⟩
  let k : Fin 5 := ⟨j%5, Nat.mod_lt _ (by decide)⟩
  let m : Move (Base p) := ((generator p ^ (n/2))⁻¹,(generator p ^ (j/5))⁻¹,0)
  have hnb : (generator p : Base p)^n = B := by simpa [uB] using congrArg Units.val hn
  have hjq : (generator p : Base p)^j = A/B := by simpa [uQ] using congrArg Units.val hj
  have bnorm : (m.1:Base p)^2 * B = (generator p:Base p)^i.val := by
    rw [← hnb]
    exact normalize_power (generator p) 2 n
  have qnorm : (m.2.1:Base p)^5 * (A/B) = (generator p:Base p)^k.val := by
    rw [← hjq]
    exact normalize_power (generator p) 5 j
  have anorm : (m.1:Base p)^2 * A * (m.2.1:Base p)^5 =
      (generator p:Base p)^(i.val + k.val) := by
    rw [pow_add, ← bnorm, ← qnorm]
    field_simp
  have rep : transform m (diagonal A B) = representative p (i,k) := by
    rw [move_diagonal m rfl, anorm, bnorm]
    rfl
  have orbitMem : representative p (i,k) ∈ orbit (diagonal A B) :=
    memOrbit.mpr ⟨m,rep⟩
  have source := memOrderFibre.mpr ⟨nd,sf,rfl⟩
  have ord := (memOrderFibre.mp (byOrbit (LPPGeometryTransfer.two_ne h) source orbitMem)).2.2
  exact Finset.mem_image.mpr ⟨(i,k),Finset.mem_univ _,ord⟩

end BitGenusPlaneDiagonal
