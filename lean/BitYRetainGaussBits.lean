module

public import BitYRetainGaussForm
public import BitYArithmeticPow

@[expose] public section

/-! All coordinates at every block, final comparison or tie correction
are linear in the binary width of the modulus. -/
namespace BitYRetainGauss
open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
variable {q : Form} {B : Basis} {m : ℤ}

open PrivateProductHNF PrivateIdealBasis
open ConcretePrivateMultiplier (index norm dot)
open KalaiClassLaw (Reduced)
variable {N : ℕ} {d : ℤ}


open BitYArithmetic (size_add size_mul)

def width (N : ℕ) := 5*N.size+18

theorem budget_bits (N : ℕ) : (2*spanBudget N).size≤width N := by
  have l : (limit N).size≤2*(3+N.size) := by
    have v := size_mul 4 N
    rw [show Nat.size 4=3 from rfl] at v
    unfold limit
    exact (size_mul _ _).trans (by omega)
  have r := size_mul 3 N
  rw [show Nat.size 3=2 from rfl] at r
  have s := size_add 2 (3*N)
  rw [show Nat.size 2=2 from rfl] at s
  have t := size_mul (limit N) (limit N)
  have z := size_mul (2+3*N) (limit N*limit N)
  have y := size_mul 2 (spanBudget N)
  rw [show Nat.size 2=2 from rfl] at y
  simp only [spanBudget,width,pow_two] at *
  omega

theorem bits_of_bound {x : ℤ} (h : |x| ≤ 2*(spanBudget N:ℤ)) :
    x.natAbs.size≤width N := by
  apply le_trans _ (budget_bits N)
  apply Nat.size_le_size
  have e : (x.natAbs : ℤ) ≤ 2*(spanBudget N:ℤ) := by rwa [Int.natCast_natAbs]
  exact_mod_cast e

structure Small (q : Form) (B : Basis) (W : ℕ) : Prop where
  x : B.x.natAbs.size≤W
  y : B.y.natAbs.size≤W
  u : B.u.natAbs.size≤W
  v : B.v.natAbs.size≤W
  first : (PrivateBoundedGauss.first q B).natAbs.size≤W
  second : (PrivateBoundedGauss.second q B).natAbs.size≤W
  mixed : (PrivateBoundedGauss.mixed q B).natAbs.size≤W
  shear : (shift q B).natAbs.size≤W

theorem all_bits (I T : Reduced N) (r : Room (form I T) B) :
    Small (form I T) B (width N) := by
  have p := positive I T
  have b := trace_bound I T
  have m : size (form I T)≤2*(spanBudget N:ℤ) := mul_le_mul_of_nonneg_left b (by decide)
  obtain ⟨x,y,u,v,c,s⟩ := r.all p
  obtain ⟨a,d⟩ := r.sides p
  refine ⟨bits_of_bound (x.trans m),bits_of_bound (y.trans m),bits_of_bound (u.trans m),
    bits_of_bound (v.trans m),?_,?_,bits_of_bound (c.trans m),bits_of_bound (s.trans m)⟩
  · apply bits_of_bound
    rw [abs_of_pos (p.left B)]
    exact (a.trans b).trans (by omega)
  · apply bits_of_bound
    rw [abs_of_pos (p.right B)]
    exact (d.trans b).trans (by omega)

theorem run_budget (I T : Reduced N) :
    let q := form I T
    let B := center q identity
    let n := (first q B).toNat.size
    n≤width N ∧ (∀ t : ℕ, Small q (run q t B) (width N)) ∧
      Small q (reduce q) (width N) := by
  intro q B n
  have h := positive I T
  have r := (start q).centered h
  have base := all_bits I T r
  refine ⟨(Nat.size_le_size ?_).trans base.first,
    fun t=>all_bits I T (r.run_bound h t),all_bits I T (final_room h)⟩
  change (first q B).toNat ≤ (first q B).natAbs
  omega

end BitYRetainGauss
#print axioms BitYRetainGauss.run_budget
