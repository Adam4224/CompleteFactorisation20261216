module

public import CommonFieldStep

@[expose] public section

/-! Astra 6.2. The object to which the concentration estimate is applied
is the semismooth parent-band statistic on the incoming child itself.
The reference population on a bad rational environment is allowed to vary. -/
noncomputable section
namespace IncomingBandLaw
open Finset FiniteExpectation FieldIncidences OriginalFieldLaw DescendantRecurrence CommonFieldStep
open scoped BigOperators Classical

theorem bandNonneg (f : Form d) (S : Finset Point) (J : Finset ℕ) (y q s : ℕ)
    (T : ℝ) (c : ℕ→ℝ) (tz : 0≤T) (cz : ∀l∈J,0≤c l) : 0≤bandScore f S J y q s T c := by
  apply sum_nonneg;intro z _
  apply sum_nonneg;intro l hl
  split
  · exact one_div_nonneg.mpr (mul_nonneg tz (cz l hl))
  · exact le_rfl

variable {E F J : Type*} [DecidableEq J]

structure Level (E F J : Type*) (d : ℕ) where
  form : Tape E F→Form d
  bands : Finset J
  parents : J→Finset ℕ
  points : J→E→Finset Point
  y : ℕ
  T : J→ℝ
  c : J→ℕ→ℝ
  Tp : ∀j∈bands,0<T j
  cp : ∀j∈bands,∀l∈parents j,0<c j l
  lp : ∀j∈bands,∀l∈parents j,0<l

def Level.test (M : Level E F J d) (j : J) (q s : ℕ) (z : Tape E F) :=
  bandScore (M.form z) (M.points j z.1) (M.parents j) M.y q s (M.T j) (M.c j)
def Level.incoming (M : Level E F J d) (q s : ℕ) (z : Tape E F) := ∑j∈M.bands,M.test j q s z
def Level.root (M : Level E F J d) (q s : ℕ) (z : Tape E F) := isRoot (M.form z) q s
def Level.count (M : Level E F J d) (j : J) (l t : ℕ) (z : Tape E F) : ℝ :=
  (candidates (M.form z) (M.points j z.1) M.y l t).card
def Level.μ (M : Level E F J d) (c : E→Law F) (j : J) (l t : ℕ) (e : E) :=
  (conditioned (c e) (fun w => M.root l t ⟨e,w⟩)).mean (fun w => M.count j l t ⟨e,w⟩)
def Level.own (M : Level E F J d) (c : E→Law F) (O : J→ℕ→ℕ→Tape E F→Prop) (j : J) (l t : ℕ)
    (z : Tape E F) := O j l t z ∨ M.μ c j l t z.1≤0 ∨
  M.count j l t z<M.μ c j l t z.1/2 ∨ 3*M.μ c j l t z.1/2<M.count j l t z

theorem Level.perBand (M : Level E F J d) (c : E→Law F) (j : J) (hj : j∈M.bands)
    (z : Tape E F) (Q : Finset ℕ) (prime : ∀q∈Q,q.Prime)
    (B : ℕ→ℕ→Tape E F→Prop) (O : J→ℕ→ℕ→Tape E F→Prop) {c₀ : ℝ} (pos : 0<c₀)
    (reference : ∀l∈M.parents j,∀t∈range l,M.root l t z → ¬O j l t z →
      c₀*(M.T j*M.c j l/l)≤M.μ c j l t z.1) :
    let f := M.form z
    let o := fun l t => M.own c O j l t z
    let b := fun q s => B q s z
    active f (M.points j z.1) (M.parents j) Q M.y o b (fun l t => M.μ c j l t z.1)≤
    CommonFieldStep.own f (M.parents j) o+
      (4/c₀)*sumLabels Q (fun q s => keep (fun w => M.root q s w ∧ B q s w) (M.test j q s) z) := by
  intro f o b
  have bound := bandDebit f (M.points j z.1) (M.parents j) Q M.y o b (fun l t => M.μ c j l t z.1)
    (M.c j) pos (M.Tp j hj) (M.lp j hj) (M.cp j hj) prime
    (fun l hl t ht rt ok => reference l hl t ht rt (fun x => ok (Or.inl x)))
    (fun l _ t _ _ ok => le_of_not_gt (fun x => ok (Or.inr (Or.inr (Or.inl x)))))
  apply bound.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mono;intro q _ s _
  by_cases hit : isRoot f q s ∧ b q s <;> simp only [keep,Level.test,Level.root,b,f] at hit ⊢ <;> simp [hit]

theorem Level.testNonneg (M : Level E F J d) (j : J) (hj : j∈M.bands) (q s : ℕ) (z : Tape E F) :
    0≤M.test j q s z := bandNonneg _ _ _ _ _ _ _ _ (M.Tp _ hj).le (fun l hl => (M.cp _ hj l hl).le)

/-- Point means and concentration of the true per-band statistics imply
the integrated incoming charge. Neither independence of bands nor
independence of the child event from the coefficient tape is assumed. -/
theorem Level.primeCharge (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (B : ℕ→Tape E F→Prop) (A : Tape E ℕ→Prop) (U : Tape E ℕ→ℝ) (b : Tape E ℕ→J→ℝ)
    {K h η : ℝ} (Kz : 0≤K) (hz : 0≤h) :
    let ν := residueEnv p q qp
    let k := coeffAt c
    let R := fun (z : Tape E ℕ) (w : F) => M.root q z.2 ⟨z.1,w⟩
    let D := density q k R
    let P := fun z => conditioned (k z) (R z)
    let X := fun (z : Tape E ℕ) j (w : F) => M.test j q z.2 ⟨z.1,w⟩
    (∀z∈ν.support,0≤U z) → (∀z∈ν.support,D z≤h) →
    (∀z∈ν.support,¬A z → 0<D z → ∑j∈M.bands,b z j≤K/q) →
    (∀z∈ν.support,¬A z → 0<D z → ∀j∈M.bands,(P z).mean (X z j)≤b z j) →
    (∀z∈ν.support,¬A z → 0<D z → ∀j∈M.bands,
      (P z).prob (fun w => (P z).mean (X z j)/2 < |X z j w-(P z).mean (X z j)|)≤η) →
    (∀z∈ν.support,¬A z → 0<D z → ∀j∈M.bands,
      (P z).mean (fun w => (X z j w/(P z).mean (X z j))^2)≤2^2) →
    (∀z∈ν.support,A z → 0<D z → (P z).mean (fun w => M.incoming q z.2 ⟨z.1,w⟩)≤(K/q)*U z) →
    (∑s∈range q,(joint p c).mean (keep (fun z => M.root q s z ∧ B s z) (M.incoming q s)))≤
    ((3*K/2)/q)*(∑s∈range q,(joint p c).prob (fun z => M.root q s z ∧ B s z))+
      (h*K*(2*Real.sqrt ((M.bands.card:ℝ)*η)+
      Real.sqrt (ν.prob A)*Real.sqrt (ν.mean (fun z => (U z)^2))))/q := by
  intro ν k R D P X uz dom ref avg tail moment exc
  let T := fun s (w : Tape E F) => ∃j∈M.bands,3*(P ⟨w.1,s⟩).mean (X ⟨w.1,s⟩ j)/2<M.test j q s w
  have qpos : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have kz : 0≤K/(q:ℝ) := div_nonneg Kz qpos.le
  have localB (z) (zmem : z∈ν.support) (good : ¬A z) (ds : 0<D z) :=
    SameFieldMeasure.bandControl (P z) M.bands (X z) (b z) (L := 2) (by norm_num)
      (fun j hj w _ => M.testNonneg _ hj _ _ _) (avg z zmem good ds)
      (tail z zmem good ds) (moment z zmem good ds)
  have cz : 0≤(3*K/2)/(q:ℝ) := by positivity
  have lz : 0≤2*(K/(q:ℝ)) := by positivity
  have v := incomingAtPrime p c q qp (M.root q) B (M.incoming q) A T U
    (η := (M.bands.card:ℝ)*η) hz cz lz kz
    (fun s w => sum_nonneg (fun j hj => M.testNonneg j hj q s w)) uz dom
    (fun z zmem good ds w _ clean => by
      have x := (localB z zmem good ds).1 w clean
      have bb := ref z zmem good ds
      change M.incoming q z.2 ⟨z.1,w⟩≤3*(∑j∈M.bands,b z j)/2 at x
      have kq : (3*K/2)/(q:ℝ)=3*(K/(q:ℝ))/2 := by ring
      rw [kq];linarith only [x,bb])
    (fun z zmem good ds => (localB z zmem good ds).2.1)
    (fun z zmem good ds => by
      apply (localB z zmem good ds).2.2.trans
      apply pow_le_pow_left₀ _ (mul_le_mul_of_nonneg_left (ref z zmem good ds) (by norm_num)) 2
      apply mul_nonneg (by norm_num)
      exact sum_nonneg (fun j hj => ((P z).mean_nonneg (fun w _ => M.testNonneg j hj _ _ _)).trans
        (avg z zmem good ds j hj)))
    exc
  apply v.trans_eq;ring

end IncomingBandLaw
#print axioms IncomingBandLaw.Level.perBand
#print axioms IncomingBandLaw.Level.primeCharge
