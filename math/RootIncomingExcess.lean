module

public import JointDescent
public import MarkedRootEnergy

@[expose] public section

/-! Astra 6.2. From unweighted complete parent bands to the positive part
of the actual incoming score and its charge on one joint field tape. -/
noncomputable section
namespace RootIncomingExcess
open Finset FiniteExpectation OriginalFieldLaw MarkedRootEnergy IncomingBandLaw CommonFieldStep
open FieldIncidences DescendantRecurrence JointDescent
open scoped BigOperators Classical
variable {Ω E F J : Type*} [DecidableEq J]

def unitBand (f : Form d) (S : Finset Point) (L : Finset ℕ) (y q s : ℕ) : ℝ :=
  ∑z∈incoming f S q s,ScalarPopulations.marked y L (fun _ => 1) (norm f z/q)

theorem bandUpper (f : Form d) (S : Finset Point) (L : Finset ℕ) (y q s : ℕ)
    (T : ℝ) (c : ℕ→ℝ) {a : ℝ} (top : ∀l∈L,1/(T*c l)≤a) :
    bandScore f S L y q s T c≤a*unitBand f S L y q s := by
  unfold bandScore unitBand
  rw [mul_sum]
  apply sum_le_sum;intro z _
  unfold ScalarPopulations.marked
  rw [mul_sum]
  apply sum_le_sum;intro l hl
  split <;> simp_all

/-- Across an octave the maximum inverse reference is controlled by each
individual reference. The division by the parent is retained in the sum. -/
theorem bandReference (S : Finset J) (L : J→Finset ℕ) (a : J→ℝ) (c c' : ℕ→ℝ)
    {T C R : ℝ} (tp : 0<T) (cz : 0≤C)
    (positive : ∀j∈S,∀l∈L j,0<c l ∧ 0≤c' l)
    (octave : ∀j∈S,∀l∈L j,a j≤C/(T*c l))
    (tilt : ∀j∈S,∀l∈L j,c' l≤R*c l) :
    T*(∑j∈S,a j*(∑l∈L j,c' l/(l:ℝ)))≤
      (C*R)*(∑j∈S,∑l∈L j,1/(l:ℝ)) := by
  simp only [mul_sum]
  apply sum_le_sum;intro j hj
  apply sum_le_sum;intro l hl
  have cp := (positive j hj l hl).1
  have less := mul_le_mul_of_nonneg_right (octave j hj l hl) (positive j hj l hl).2
  have sl := mul_le_mul_of_nonneg_left (tilt j hj l hl) (div_nonneg cz (mul_pos tp cp).le)
  have step : T*(a j*c' l)≤C*R := by
    apply (mul_le_mul_of_nonneg_left (less.trans sl) tp.le).trans_eq
    field_simp [tp.ne',cp.ne'] <;> ring
  simpa only [←mul_div_assoc,mul_one] using div_le_div_of_nonneg_right step (Nat.cast_nonneg l)

theorem excess (p : Law Ω) (w : Ω→ℝ) (S : Finset J) (a b : J→ℝ)
    (Z U : J→Ω→ℝ) (I H M : Ω→ℝ) {k n v σ : ℝ}
    (nz : ∀x∈p.support,0≤w x) (kz : 0≤k) (vz : 0≤v) (sz : 0≤σ)
    (az : ∀j∈S,0≤a j) (bz : ∀j∈S,0≤b j)
    (dom : ∀x∈p.support,I x≤∑j∈S,a j*Z j x)
    (clip : ∀x∈p.support,∀j∈S,U j x≤k*b j*M x)
    (raw : ∀x∈p.support,M x≤n+|H x|)
    (population : integral p w (fun x => (H x)^2)≤v^2)
    (residual : ∀j∈S,integral p w (fun x => (Z j x-U j x)^2)≤(σ*b j)^2) :
    let A := ∑j∈S,a j*b j
    integral p w (fun x => (max (I x-k*A*n) 0)^2)≤(A*(k*v+σ))^2 := by
  intro A
  let B := fun j x => a j*|Z j x-U j x|
  let H' := fun x => (k*A)*|H x|
  let V := fun x => ∑j∈S,B j x
  have Al : 0≤A := sum_nonneg (fun j hj => mul_nonneg (az j hj) (bz j hj))
  have Kz := mul_nonneg kz Al
  have enH : integral p w (fun x => (H' x)^2)≤((k*A)*v)^2 := by
    dsimp only [H'];rw [sqScale,mul_pow (k*A) v];simp only [sq_abs]
    exact mul_le_mul_of_nonneg_left population (sq_nonneg _)
  have per (j) (hj : j∈S) : integral p w (fun x => (B j x)^2)≤((a j*b j)*σ)^2 := by
    dsimp only [B];rw [sqScale];simp only [sq_abs]
    apply (mul_le_mul_of_nonneg_left (residual j hj) (sq_nonneg _)).trans_eq
    ring
  have enV := sqSum p w S B (fun j => (a j*b j)*σ) nz
    (fun j hj => mul_nonneg (mul_nonneg (az j hj) (bz j hj)) sz) per
  rw [←sum_mul] at enV
  have energy := sqAdd p w H' V nz (mul_nonneg Kz vz) (mul_nonneg Al sz) enH enV
  have perX (x) (hx : x∈p.support) : max (I x-k*A*n) 0≤H' x+V x := by
    have point (j) (hj : j∈S) : a j*Z j x≤(a j*b j)*(k*M x)+B j x := by
      have u := clip x hx j hj
      have z := le_abs_self (Z j x-U j x)
      have actual : Z j x≤k*b j*M x+|Z j x-U j x| := by linarith only [u,z]
      simpa only [B,mul_add] using (mul_le_mul_of_nonneg_left actual (az j hj)).trans_eq (by ring :
        a j*(k*b j*M x+|Z j x-U j x|)=(a j*b j)*(k*M x)+B j x)
    have sum := (dom x hx).trans (sum_le_sum point)
    rw [sum_add_distrib,←sum_mul] at sum
    have r := mul_le_mul_of_nonneg_left (raw x hx) Kz
    apply max_le
    · change I x-k*A*n≤k*A*|H x|+∑j∈S,B j x
      change I x≤A*(k*M x)+∑j∈S,B j x at sum
      linarith only [sum,r]
    · exact add_nonneg (mul_nonneg Kz (abs_nonneg _)) (sum_nonneg (fun j hj => mul_nonneg (az j hj) (abs_nonneg _)))
  apply (MarkedRootEnergy.mono p w _ _ nz (fun x hx => pow_le_pow_left₀ (le_max_right _ _) (perX x hx) 2)).trans
  exact energy.trans_eq (by ring)

/-- The probability law on a rational environment and a residue, followed
by a coefficient tape conditioned on the actual polynomial root. -/
def tapeLaw (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q) :=
  joint (residueEnv p q qp) (rootLaw M c q)
def weight (M : Level E F J d) (c : E→Law F) (q : ℕ) (z : Tape (Tape E ℕ) F) :=
  rootWeight M c q z.1
def observe (f : ℕ→Tape E F→ℝ) (z : Tape (Tape E ℕ) F) := f z.1.2 ⟨z.1.1,z.2⟩
def event (B : ℕ→Tape E F→Prop) (z : Tape (Tape E ℕ) F) := B z.1.2 ⟨z.1.1,z.2⟩

theorem disintegrate (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (f : ℕ→Tape E F→ℝ) :
    integral (tapeLaw M p c q qp) (weight M c q) (observe f)=
      ∑s∈range q,(joint p c).mean (keep (M.root q s) (f s)) := by
  have h := MarkedRootEnergy.original (residueEnv p q qp) (coeffAt c) (rootAt M q) (q:ℝ) (observe f)
  exact h.trans (residueSum p c q qp (fun s => keep (M.root q s) (f s)))

theorem selectionAtPrime (M : Level E F J d) (p : Law E) (c : E→Law F)
    (q : ℕ) (qp : 0<q) (B : ℕ→Tape E F→Prop) {cap err : ℝ} (ez : 0≤err)
    (sq : integral (tapeLaw M p c q qp) (weight M c q) (fun x => (max (observe (M.incoming q) x-cap) 0)^2)≤err^2) :
    let mass := ∑s∈range q,(joint p c).prob (fun z => M.root q s z ∧ B s z)
    (∑s∈range q,(joint p c).mean (keep (fun z => M.root q s z ∧ B s z) (M.incoming q s))) ≤
      cap*mass+Real.sqrt mass*err := by
  intro m
  have maskedEq (f : ℕ→Tape E F→ℝ) (s) :
      keep (M.root q s) (keep (B s) (f s))=keep (fun z => M.root q s z ∧ B s z) (f s) := by
    funext x;by_cases a : M.root q s x <;> by_cases b : B s x <;> simp [keep,a,b]
  have chiEq (s) :
      keep (M.root q s) (fun z => if B s z then (1:ℝ) else 0)=
        fun z => if M.root q s z ∧ B s z then 1 else 0 := by
    funext x;by_cases a : M.root q s x <;> by_cases b : B s x <;> simp [keep,a,b]
  have probEq : size (tapeLaw M p c q qp) (weight M c q) (event B)=m := by
    have t := disintegrate M p c q qp (fun s z => if B s z then 1 else 0)
    simp only [chiEq] at t
    refine Eq.trans ?_ (t.trans ?_)
    · unfold size integral
      apply (tapeLaw M p c q qp).congr;intro x _
      by_cases b : B x.1.2 ⟨x.1.1,x.2⟩ <;> simp [event,observe,b]
    · apply sum_congr rfl;intro s _
      apply (joint p c).congr;intro z _
      by_cases b : M.root q s z ∧ B s z <;> simp [b]
  have charge := disintegrate M p c q qp (fun s => keep (B s) (M.incoming q s))
  simp only [maskedEq] at charge
  rw [←charge,←probEq]
  exact selection _ _ _ _ (fun x _ => nonnegativeDensity _ _ (Nat.cast_nonneg q) _) ez sq

end RootIncomingExcess
#print axioms RootIncomingExcess.bandReference
#print axioms RootIncomingExcess.excess
#print axioms RootIncomingExcess.selectionAtPrime
