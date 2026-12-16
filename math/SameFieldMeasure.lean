module

public import FieldIncidences

@[expose] public section

/-! Astra 6.2. Incoming weights and descendant badness share the coefficient
tape. No independence or posterior estimate for the selected child is used. -/
noncomputable section
namespace SameFieldMeasure
open Finset FiniteExpectation OriginalFieldLaw
open scoped BigOperators Classical

variable {I E F : Type*} [DecidableEq I]

theorem finiteUnion (p : Law F) (J : Finset I) (A : I→F→Prop) :
    p.prob (fun w => ∃j∈J,A j w)≤∑j∈J,p.prob (A j) := by
  induction J using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,false_and,exists_false,Law.prob,if_false,Law.mean_const,sum_empty,le_refl]
  | @insert j J hj ih =>
    have cover (w) (_ : w∈p.support) :
        (∃i∈insert j J,A i w) → A j w ∨ ∃i∈J,A i w := by
      rintro ⟨i,hi,ha⟩
      rcases mem_insert.mp hi with eq|mem
      · exact Or.inl (eq ▸ ha)
      · exact Or.inr ⟨_,mem,ha⟩
    rw [sum_insert hj]
    exact (p.prob_mono cover).trans ((p.union _ _).trans (add_le_add_right ih _))

theorem maskedCS (p : Law F) (A : F→Prop) (X : F→ℝ) :
    p.mean (keep A X)≤Real.sqrt (p.prob A)*Real.sqrt (p.mean (fun w => (X w)^2)) := by
  apply (exceptionalFirst p A X).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact p.mono (fun w _ => by by_cases a : A w <;> simp [keep,a,sq_nonneg])

theorem meanZeroSquare (p : Law F) (X : F→ℝ) (nonneg : ∀w∈p.support,0≤X w)
    (zero : p.mean X=0) : p.mean (fun w => (X w)^2)=0 := by
  have each := (sum_eq_zero_iff_of_nonneg (fun w hw => mul_nonneg (p.positive w hw) (nonneg w hw))).mp zero
  apply sum_eq_zero;intro w hw
  change p.weight w*(X w)^2=0
  rcases mul_eq_zero.mp (each w hw) with ez|ez <;> simp [ez]

theorem bandSquare (p : Law F) (X : F→ℝ) {b L : ℝ}
    (nonneg : ∀w∈p.support,0≤X w) (bound : p.mean X≤b)
    (norm : p.mean (fun w => (X w/p.mean X)^2)≤L^2) :
    p.mean (fun w => (X w)^2)≤(L*b)^2 := by
  rcases (p.mean_nonneg nonneg).eq_or_lt with hz|hp
  · rw [meanZeroSquare p X nonneg hz.symm];exact sq_nonneg _
  · have sc : p.mean (fun w => (X w/p.mean X)^2)=p.mean (fun w => (X w)^2)/(p.mean X)^2 := by
      simp only [div_pow,Law.mean,←mul_div_assoc,←sum_div]
    rw [sc,div_le_iff₀ (sq_pos_of_pos hp)] at norm
    rw [mul_pow]
    exact norm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le bound 2) (sq_nonneg _))

theorem sumSquares (p : Law F) (J : Finset I) (X : I→F→ℝ) (b : I→ℝ)
    (bz : ∀j∈J,0≤b j) (per : ∀j∈J,p.mean (fun w => (X j w)^2)≤(b j)^2) :
    p.mean (fun w => (∑j∈J,X j w)^2)≤(∑j∈J,b j)^2 := by
  induction J using Finset.induction_on with
  | empty => simp [p.mean_const]
  | @insert j J hj ih =>
    have sub := subset_insert j J
    have old := ih (fun i hi => bz i (sub hi)) (fun i hi => per i (sub hi))
    simp only [sum_insert hj]
    exact StrongConcentration.addSquare p (X j) (fun w => ∑i∈J,X i w)
      (bz j (mem_insert_self ..)) (sum_nonneg (fun i hi => bz i (sub hi)))
      (per j (mem_insert_self ..)) old

/-- All bands are evaluated on one fresh coefficient draw. The failure
event is the union of their upward deviations from their own means. -/
theorem bandControl (p : Law F) (J : Finset I) (X : I→F→ℝ) (b : I→ℝ) {L η : ℝ} (lz : 0≤L)
    (xz : ∀j∈J,∀w∈p.support,0≤X j w)
    (mean : ∀j∈J,p.mean (X j)≤b j)
    (tail : ∀j∈J,p.prob (fun w => p.mean (X j)/2 < |X j w-p.mean (X j)|)≤η)
    (second : ∀j∈J,p.mean (fun w => (X j w/p.mean (X j))^2)≤L^2) :
    let V := fun w => ∑j∈J,X j w
    let B := ∑j∈J,b j
    let T := fun w => ∃j∈J,3*p.mean (X j)/2<X j w
    (∀w,¬T w → V w≤3*B/2) ∧ p.prob T≤(J.card:ℝ)*η ∧
      p.mean (fun w => (V w)^2)≤(L*B)^2 := by
  intro V B T
  have bz (i) (hi : i∈J) : 0≤b i := (p.mean_nonneg (xz i hi)).trans (mean i hi)
  constructor
  · intro w ok
    have low (j) (hj : j∈J) : X j w≤3*b j/2 := by
      have h : X j w≤3*p.mean (X j)/2 := not_lt.mp (fun bad => ok ⟨j,hj,bad⟩)
      linarith only [h,mean j hj]
    apply (sum_le_sum low).trans_eq
    dsimp only [B];rw [←sum_div,←mul_sum]
  constructor
  · apply (finiteUnion p J (fun j w => 3*p.mean (X j)/2<X j w)).trans
    have events (j) (hj : j∈J) : p.prob (fun w => 3*p.mean (X j)/2<X j w)≤η := by
      apply (p.prob_mono _).trans (tail j hj);intro w _ high
      have a := le_abs_self (X j w-p.mean (X j));linarith only [high,a]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum events
  · have all := sumSquares p J X (fun j => L*b j) (fun j hj => mul_nonneg lz (bz j hj))
      (fun j hj => bandSquare p (X j) (xz j hj) (mean j hj) (second j hj))
    rwa [←mul_sum] at all

/-- Arbitrary dependence of the child indicator on the incoming count is
allowed. The typical coefficient is linear in the probability of badness. -/
theorem badSelection (p : Law F) (B T : F→Prop) (I : F→ℝ) {cap L η : ℝ}
    (cz : 0≤cap) (lz : 0≤L) (iz : ∀w∈p.support,0≤I w)
    (typical : ∀w∈p.support,¬T w → I w≤cap)
    (exceptional : p.prob T≤η) (moment : p.mean (fun w => (I w)^2)≤L^2) :
    p.mean (keep B I)≤cap*p.prob B+Real.sqrt η*L := by
  have split : p.mean (keep B I)≤cap*p.prob B+p.mean (keep T I) := by
    rw [Law.prob,←p.mean_scale,←p.mean_add]
    apply p.mono;intro w hw
    by_cases t : T w <;> by_cases b : B w
    · simp only [keep,b,t,if_true,mul_one];linarith only [cz]
    · simp only [keep,b,t,if_true,if_false,mul_zero,zero_add];exact iz w hw
    · simpa only [keep,b,t,if_false,if_true,mul_one,add_zero] using typical w hw t
    · simp [keep,b,t]
  have err := (maskedCS p T I).trans (mul_le_mul (Real.sqrt_le_sqrt exceptional)
    ((Real.sqrt_le_left lz).mpr moment) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact split.trans (add_le_add_right err _)

def raw (p : Law E) (c : E→Law F) (R : E→F→Prop) (f : Tape E F→ℝ) :=
  (joint p c).mean (keep (fun z : Tape E F => R z.1 z.2) f)

theorem rawIntegral (p : Law E) (c : E→Law F) (R : E→F→Prop) (q : ℝ) (f : Tape E F→ℝ) :
    q*raw p c R f=p.mean (fun e => density q c R e*
      (conditioned (c e) (R e)).mean (fun w => f ⟨e,w⟩)) := by
  rw [raw,jointMean,←p.mean_scale]
  apply p.congr;intro e _
  rw [density,mul_assoc,conditionalIntegral];rfl

theorem probNonneg (p : Law E) (A : E→Prop) : 0≤p.prob A :=
  p.mean_nonneg (fun e _ => by split <;> norm_num)

theorem incomingCharge (p : Law E) (c : E→Law F) (R : E→F→Prop) {q : ℝ} (qz : 0≤q)
    (A : E→Prop) (B T : Tape E F→Prop) (I : Tape E F→ℝ) (U : E→ℝ)
    {h cap L η V : ℝ} (hz : 0≤h) (cz : 0≤cap) (lz : 0≤L) (vz : 0≤V)
    (iz : ∀z,0≤I z) (uz : ∀e∈p.support,0≤U e) :
    let d := density q c R
    let P := fun e => conditioned (c e) (R e)
    (∀e∈p.support,d e≤h) →
    (∀e∈p.support,¬A e → 0<d e → ∀w∈(P e).support,¬T ⟨e,w⟩ → I ⟨e,w⟩≤cap) →
    (∀e∈p.support,¬A e → 0<d e → (P e).prob (fun w => T ⟨e,w⟩)≤η) →
    (∀e∈p.support,¬A e → 0<d e → (P e).mean (fun w => (I ⟨e,w⟩)^2)≤L^2) →
    (∀e∈p.support,A e → 0<d e → (P e).mean (fun w => I ⟨e,w⟩)≤V*U e) →
    q*raw p c R (keep B I)≤cap*(q*(joint p c).prob (fun z => R z.1 z.2 ∧ B z))+
      h*(Real.sqrt η*L+V*(Real.sqrt (p.prob A)*Real.sqrt (p.mean (fun e => (U e)^2)))) := by
  intro d P dom typical tail moment rational
  let b := fun e => (P e).prob (fun w => B ⟨e,w⟩)
  let inc := fun e => (P e).mean (fun w => keep B I ⟨e,w⟩)
  let H := Real.sqrt η*L
  have sz : 0≤H := mul_nonneg (Real.sqrt_nonneg _) lz
  have per (e) (he : e∈p.support) :
      d e*inc e≤cap*(d e*b e)+h*H+(h*V)*keep A U e := by
    have dz : 0≤d e := nonnegativeDensity c R qz e
    have bz : 0≤b e := probNonneg (P e) _
    have z₁ : 0≤cap*(d e*b e) := mul_nonneg cz (mul_nonneg dz bz)
    have z₂ : 0≤h*H := mul_nonneg hz sz
    have zu : 0≤keep A U e := by by_cases a : A e <;> simp [keep,a,uz e he]
    rcases dz.eq_or_lt with de|de
    · rw [←de,zero_mul,zero_mul,mul_zero,zero_add]
      exact add_nonneg z₂ (mul_nonneg (mul_nonneg hz vz) zu)
    by_cases a : A e
    · have monotone : inc e≤(P e).mean (fun w => I ⟨e,w⟩) :=
        (P e).mono (fun w _ => by by_cases bw : B ⟨e,w⟩ <;> simp [keep,bw,iz])
      have selected := monotone.trans (rational e he a de)
      have s := (mul_le_mul_of_nonneg_left selected dz).trans
        (mul_le_mul_of_nonneg_right (dom e he) (mul_nonneg vz (uz e he)))
      rw [show h*(V*U e)=(h*V)*U e by ring] at s
      rw [keep,if_pos a]
      linarith only [s,z₁,z₂]
    · have s := badSelection (P e) (fun w => B ⟨e,w⟩) (fun w => T ⟨e,w⟩) (fun w => I ⟨e,w⟩)
        cz lz (fun w _ => iz ⟨e,w⟩) (typical e he a de) (tail e he a de) (moment e he a de)
      change inc e≤cap*b e+H at s
      have s' := mul_le_mul_of_nonneg_left s dz
      have hh := mul_le_mul_of_nonneg_right (dom e he) sz
      rw [keep,if_neg a,mul_zero,add_zero]
      linarith only [s',hh]
  have total := p.mono per
  rw [p.mean_add,p.mean_add,p.mean_scale,p.mean_const,p.mean_scale] at total
  have indicator : raw p c R (fun z => if B z then 1 else 0)=
      (joint p c).prob (fun z => R z.1 z.2 ∧ B z) := by
    apply (joint p c).congr;intro z _
    by_cases r : R z.1 z.2 <;> by_cases b : B z <;> simp [keep,r,b]
  have chi : q*(joint p c).prob (fun z => R z.1 z.2 ∧ B z)=p.mean (fun e => d e*b e) := by
    rw [←indicator];exact rawIntegral p c R q _
  rw [rawIntegral,chi]
  apply total.trans
  have rare := mul_le_mul_of_nonneg_left (maskedCS p A U) (mul_nonneg hz vz)
  dsimp only [H] at *
  linarith only [rare]

end SameFieldMeasure
#print axioms SameFieldMeasure.bandControl
#print axioms SameFieldMeasure.badSelection
#print axioms SameFieldMeasure.incomingCharge
