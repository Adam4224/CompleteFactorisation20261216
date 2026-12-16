module

public import BitYSparseEstimate
public import BitPublicReconstructionReserve

@[expose] public section

/-! Uniform upper bounds over any family of reached backend inputs.
The family can be empty at some input sizes. -/
namespace BitYBackend
open Filter Real IntegerInputScales
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

abbrev Cost (X : ℕ→Type) := ∀ N,X N→ℕ

structure Rate {X : ℕ→Type} (a : ℝ) (f : Cost X) : Prop where
  sign : 0≤a
  bound : ∀ η : ℝ,0<η→∀ᶠ N : ℕ in atTop, ∀ x : X N,(f N x:ℝ) ≤ exp ((a+η)*H N)

namespace Rate
variable {X : ℕ→Type} {a b : ℝ} {f g : Cost X}

theorem small {u : ℕ→ℕ} (h : BitYSparse.Small u) :
    Rate (X:=X) 0 (fun N _=>u N) := by
  refine ⟨le_rfl,fun η pos=>?_⟩
  filter_upwards [h η pos] with N hN
  rw [zero_add]
  exact fun _=>hN

theorem c (n : ℕ) : Rate (X:=X) 0 (fun _ _=>n) := small (BitYSparse.Small.const n)
theorem bits : Rate (X:=X) 0 (fun N _=>N.size) := small BitYSparse.Small.size

theorem mono (hf : Rate a f) (h : ∀ᶠ N : ℕ in atTop,∀ x : X N,g N x≤f N x) : Rate a g := by
  refine ⟨hf.sign,fun η pos=>?_⟩
  filter_upwards [hf.bound η pos,h] with N up le
  exact fun x=>(Nat.cast_le.mpr (le x)).trans (up x)

theorem widen (hf : Rate a f) (h : a≤b) : Rate b f := by
  refine ⟨hf.sign.trans h,fun η pos=>?_⟩
  filter_upwards [hf.bound η pos,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0]
    with N up H0
  exact fun x=>(up x).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (add_le_add_left h _) H0))

theorem add (hf : Rate a f) (hg : Rate a g) : Rate a (fun N x=>f N x+g N x) := by
  refine ⟨hf.sign,fun η pos=>?_⟩
  filter_upwards [hf.bound _ (half_pos pos),hg.bound _ (half_pos pos),
    BitYSparse.constant_rate (half_pos pos) (by norm_num : (0:ℝ)<2)] with N h k two
  intro x
  rw [Nat.cast_add]
  apply (add_le_add (h x) (k x)).trans
  rw [←two_mul]
  apply (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans_eq
  rw [←exp_add]; congr 1; ring

theorem max (hf : Rate a f) (hg : Rate a g) : Rate a (fun N x=>Max.max (f N x) (g N x)) :=
  (hf.add hg).mono (Eventually.of_forall fun _ _=>max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem mul (hf : Rate a f) (hg : Rate b g) : Rate (a+b) (fun N x=>f N x*g N x) := by
  refine ⟨add_nonneg hf.sign hg.sign,fun η pos=>?_⟩
  filter_upwards [hf.bound _ (half_pos pos),hg.bound _ (half_pos pos)] with N h k
  intro x
  rw [Nat.cast_mul]
  apply (mul_le_mul (h x) (k x) (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
  rw [←exp_add]; congr 1; ring

theorem left (hf : Rate 0 f) (hg : Rate a g) : Rate a (fun N x=>f N x*g N x) :=
  (hf.mul hg).widen (zero_add _).le

theorem right (hf : Rate a f) (hg : Rate 0 g) : Rate a (fun N x=>f N x*g N x) :=
  (hf.mul hg).widen (add_zero _).le

theorem times (hf : Rate a f) (hg : Rate a g) : Rate (2*a) (fun N x=>f N x*g N x) :=
  (hf.mul hg).widen (two_mul _).symm.le

theorem square (hf : Rate a f) : Rate (2*a) (fun N x=>f N x^2) := by
  simp only [pow_two]
  exact hf.times hf

theorem pow (hf : Rate 0 f) (p : ℕ) : Rate 0 (fun N x=>f N x^p) := by
  induction p with
  | zero => simp only [pow_zero]; exact c 1
  | succ p ih => simp only [pow_succ]; exact ih.left hf

theorem double (hf : Rate a f) : Rate (2*a) f :=
  hf.widen ((two_mul a).symm.le.trans' (le_add_of_nonneg_right hf.sign))

theorem size (hf : Rate a f) : Rate 0 (fun N x=>(f N x).size) := by
  have plus : 0<a+1 := add_pos_of_nonneg_of_pos hf.sign zero_lt_one
  refine (bits.add (c 1)).mono ?_
  filter_upwards [hf.bound 1 zero_lt_one,BitYSparse.outer_width plus] with N upper width
  intro x
  have h := Nat.size_le_size (show f N x≤2^N.size by exact_mod_cast (upper x).trans width)
  rwa [Nat.size_pow] at h

end Rate
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Rate.size
