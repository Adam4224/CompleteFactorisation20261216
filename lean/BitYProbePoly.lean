module

public import BitProbePaidCursor

@[expose] public section

/-! Uniform polynomial bounds across all entries of an indexed family.
Each bound is in the input bit length, with one constant and exponent
for the whole family. -/
namespace BitYProbe
set_option autoImplicit false
universe u
variable {ι : Type u}

def Poly (b f : ι → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ i, f i ≤ C * (b i+1)^d

namespace Poly
variable {b f g : ι → ℕ}

theorem self (b : ι → ℕ) : Poly b b :=
  ⟨1,1,fun i=>by simp⟩

theorem const (n : ℕ) : Poly b (fun _=>n) :=
  ⟨n,0,fun i=>by simp⟩

theorem mono (h : Poly b g) (le : ∀ i, f i≤g i) : Poly b f := by
  obtain ⟨C,d,bound⟩ := h
  exact ⟨C,d,fun i=>(le i).trans (bound i)⟩

theorem add (x : Poly b f) (y : Poly b g) : Poly b (fun i=>f i+g i) := by
  obtain ⟨A,d,ha⟩ := x
  obtain ⟨B,e,hb⟩ := y
  refine ⟨A+B,max d e,fun i=>?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((ha i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hb i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

theorem mul (x : Poly b f) (y : Poly b g) : Poly b (fun i=>f i*g i) := by
  obtain ⟨A,d,ha⟩ := x
  obtain ⟨B,e,hb⟩ := y
  refine ⟨A*B,d+e,fun i=>?_⟩
  rw [pow_add,mul_mul_mul_comm A B]
  exact Nat.mul_le_mul (ha i) (hb i)

theorem pow (x : Poly b f) (j : ℕ) : Poly b (fun i=>f i^j) := by
  obtain ⟨C,d,h⟩ := x
  refine ⟨C^j,d*j,fun i=>?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h i) _

theorem max (x : Poly b f) (y : Poly b g) : Poly b (fun i=>max (f i) (g i)) :=
  (x.add y).mono fun _=>by omega

theorem sub (x : Poly b f) (g : ι → ℕ) : Poly b (fun i=>f i-g i) :=
  x.mono fun _=>Nat.sub_le _ _

theorem size (x : Poly b f) : Poly b (fun i=>(f i).size) :=
  x.mono fun _=>Nat.size_le.mpr Nat.lt_two_pow_self

theorem clog (x : Poly b f) : Poly b (fun i=>Nat.clog 2 (f i)) :=
  x.mono fun _=>Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem log (x : Poly b f) : Poly b (fun i=>Nat.log 2 (f i)) :=
  x.clog.mono fun _=>Nat.log_le_clog _ _

theorem size_pow (x : Poly b f) : Poly b (fun i=>Nat.size (2^f i)) := by
  simp only [Nat.size_pow]
  exact x.add (const 1)

end Poly
end BitYProbe
set_option linter.hashCommand false in
#print axioms BitYProbe.Poly.pow
