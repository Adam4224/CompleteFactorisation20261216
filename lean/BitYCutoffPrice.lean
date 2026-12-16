module

public import BitYCutoff
public import BitXHeapInvocation

@[expose] public section

/-! At the integer cutoff, every fixed register count has a polynomial
simulation overhead. The second input may carry a packed batch descriptor
as long as its bit length is eventually linear in the main input length. -/
noncomputable section
namespace BitYCutoff
open Filter Real BitXHeap
open IntegerInputScales (H)
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)

def Poly (u : ℕ → ℕ) : Prop :=
  ∃ A m : ℕ, ∀ᶠ N : ℕ in atTop, u N ≤ A * (1 + N.size)^m

namespace Poly

variable {u v : ℕ → ℕ}

theorem const (c : ℕ) : Poly (fun _ => c) :=
  ⟨c,0,Eventually.of_forall (by simp)⟩

theorem size : Poly Nat.size := ⟨1,1,Eventually.of_forall (by simp)⟩

theorem mono (hv : Poly v) (h : ∀ᶠ N : ℕ in atTop, u N ≤ v N) : Poly u := by
  obtain ⟨A,m,hh⟩ := hv
  exact ⟨A,m, (h.and hh).mono (fun _ z => z.1.trans z.2)⟩

theorem add (hu : Poly u) (hv : Poly v) : Poly (fun N => u N + v N) := by
  obtain ⟨A,m,ha⟩ := hu
  obtain ⟨B,n,hb⟩ := hv
  refine ⟨A+B,m+n,?_⟩
  filter_upwards [ha,hb] with N h₁ h₂
  rw [add_mul]
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega) (by omega)))) (h₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega) (by omega))))

theorem mul (hu : Poly u) (hv : Poly v) : Poly (fun N => u N * v N) := by
  obtain ⟨A,m,ha⟩ := hu
  obtain ⟨B,n,hb⟩ := hv
  refine ⟨A*B,m+n,?_⟩
  filter_upwards [ha,hb] with N h₁ h₂
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul h₁ h₂

theorem overhead (r : ℕ) (hu : Poly u) (hv : Poly v) :
    Poly (fun N => Q r N.size (u N) (v N) + D r (N.size + u N + v N + 1)) := by
  have hw := ((size.add hu).add hv).add (const 1)
  let w := fun N : ℕ => N.size + u N + v N + 1
  have hs : Poly (fun N => sweepMax r (w N)) :=
    (hw.add (const 1)).mul ((const 128).mul
      ((const 1).add ((const (r+64)).mul (hw.add (const 1)))))
  have ht : Poly (fun N => slotMax r (w N)) :=
    (((const 2).mul hw).add (const 1)).mul (hs.add
      ((const 1).add (((const 3).mul hw).add (const 1))))
  have h8 := (const 8).mul hs
  have hc := h8.add ht
  have hd := (h8.add (((const 2).mul ht).add (const 1))).add hc
  have hi := ((size.add hu).add (const 1)).mul hc
  exact (((((((const r).add hw).add (const 1)).mul h8).add hi).add hi).add
    ((size.add (const 1)).mul h8)).add hd

end Poly

variable {k r l C : ℕ}

theorem price_poly (r : ℕ) (late : 15 ≤ k) (j : ℕ → ℕ)
    (small : Poly (fun N => (j N).size)) :
    ∀ᶠ N : ℕ in atTop,
      ((Q r N.size (j N).size (f k N).size +
        (1 + f k N) * D r (N.size + (j N).size + (f k N).size + 1) : ℕ):ℝ) ≤
        exp ((pivot k + epsilon k)*H N) := by
  have hf : Poly (fun N => (f k N).size) :=
    Poly.size.mono ((le_input late).mono fun _ h => Nat.size_le_size h)
  obtain ⟨A,m,h⟩ := Poly.overhead r small hf
  filter_upwards [h,f_price late A m] with N hp he
  apply le_trans _ he
  apply Nat.cast_le.mpr
  refine le_trans ?_ (Nat.mul_le_mul_right (1+f k N) hp)
  rw [mul_comm (1+f k N),add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _

theorem price_packed (r : ℕ) {k C : ℕ} (late : 15 ≤ k) (j : ℕ → ℕ)
    (small : ∀ᶠ N : ℕ in atTop, (j N).size ≤ C*(N.size+1)) :
    ∀ᶠ N : ℕ in atTop,
      ((Q r N.size (j N).size (f k N).size +
        (1 + f k N) * D r (N.size + (j N).size + (f k N).size + 1) : ℕ):ℝ) ≤
        exp ((pivot k + epsilon k)*H N) := by
  apply price_poly r late
  exact ⟨C,1,small.mono fun N h => by simpa only [pow_one,add_comm 1] using h⟩

theorem price (r : ℕ) (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop,
      ((Q r N.size k.size (f k N).size +
        (1 + f k N) * D r (N.size + k.size + (f k N).size + 1) : ℕ):ℝ) ≤
        exp ((pivot k + epsilon k)*H N) :=
  price_poly r late (fun _ => k) (Poly.const _)

def invokePacked (p : Program r l) (j : ℕ → ℕ) (N k : ℕ) :=
  invocation p N (j N) (f k N)

def invoke (p : Program r l) (N k : ℕ) := invocation p N k (f k N)

theorem cost_poly (p : Program r l) (late : 15 ≤ k) (j : ℕ → ℕ)
    (small : Poly (fun N => (j N).size)) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      ((invokePacked p j N k).mount:ℝ) + (((invokePacked p j N k).extra:ℝ)+1)*
        (((invokePacked p j N k).limit:ℝ)+1) ≤ exp ((pivot k + epsilon k)*H N) := by
  filter_upwards [price_poly r late j small] with N hp
  intro _
  simp only [invokePacked, invocation]
  rw [←Nat.cast_one (R := ℝ), ←Nat.cast_add, Nat.sub_add_cancel (D_pos _ _)]
  push_cast at hp ⊢
  convert hp using 1
  ring

theorem cost_packed (p : Program r l) {k C : ℕ} (late : 15 ≤ k) (j : ℕ → ℕ)
    (small : ∀ᶠ N : ℕ in atTop, (j N).size ≤ C*(N.size+1)) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      ((invokePacked p j N k).mount:ℝ) + (((invokePacked p j N k).extra:ℝ)+1)*
        (((invokePacked p j N k).limit:ℝ)+1) ≤ exp ((pivot k + epsilon k)*H N) := by
  apply cost_poly p late
  exact ⟨C,1,small.mono fun N h => by simpa only [pow_one,add_comm 1] using h⟩

theorem cost (p : Program r l) (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      ((invoke p N k).mount:ℝ) + (((invoke p N k).extra:ℝ)+1)*
        (((invoke p N k).limit:ℝ)+1) ≤ exp ((pivot k + epsilon k)*H N) :=
  cost_poly p late (fun _ => k) (Poly.const _)

/-- Packed indices can vary with the schedule. The charged attempt
always uses the same mounted program. -/
def scheduled (p : Program r l) (j : ℕ → ℕ → ℕ) (N k : ℕ) :=
  invokePacked p (j k) N k

open scoped Classical in
theorem composite (p : Program r l) (j : ℕ → ℕ → ℕ) (late : 15 ≤ k)
    (small : Poly (fun N => (j k N).size)) {keep : ℝ} (hp : 0 < keep)
    (wins : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      (scheduled p j N k).Retains (if BitInput.admissible N then
        keep / (MainPrivateGenusLimit.squareMapCard N:ℝ) else 3/4)) :
    BitScheduleLimsup.CompositePrice (BitXInterface.attempts (scheduled p j)) k
      (pivot k + 3 * epsilon k) := by
  rw [show pivot k + 3 * epsilon k = (pivot k + epsilon k) + 2 * epsilon k by ring]
  exact BitXInterface.to_price (scheduled p j) (add_nonneg (pivot_nonneg late) (e_pos k).le)
    (e_pos k) hp wins (cost_poly p late (j k) small)

end BitYCutoff

set_option linter.hashCommand false in
#print axioms BitYCutoff.price_packed
set_option linter.hashCommand false in
#print axioms BitYCutoff.composite
