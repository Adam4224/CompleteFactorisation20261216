module

public import SameFieldMeasure
public import SignedPhases

@[expose] public section

/-! Astra 6.2. Loss of actual smooth candidates, charging a bad child on the
very same form, and the uniform residue average in the original field law. -/
noncomputable section
namespace DescendantRecurrence
open Finset FieldIncidences FiniteExpectation OriginalFieldLaw
open scoped BigOperators Classical

def clean (f : Form d) (S : Finset Point) (y l t : ℕ) (Q : Finset ℕ) (B : ℕ→ℕ→Prop) :=
  (candidates f S y l t).filter (fun z => ∀q∈Q,∀s∈range q,atChild f l q s z → ¬B q s)

theorem lost (f : Form d) (S : Finset Point) (y l t : ℕ) (Q : Finset ℕ) (B : ℕ→ℕ→Prop) :
    ((candidates f S y l t).card:ℝ)≤(clean f S y l t Q B).card+
    ∑q∈Q,∑s∈range q,if B q s then (X f S y l t q s:ℝ) else 0 := by
  let P := candidates f S y l t
  let live (z) := ∀q∈Q,∀s∈range q,atChild f l q s z → ¬B q s
  let hit (z q s) : ℝ := if atChild f l q s z ∧ B q s then 1 else 0
  have pos (z q s) : 0≤hit z q s := by dsimp only [hit];split <;> norm_num
  have point (z : Point) (_ : z∈P) :
      (1:ℝ)≤(if live z then 1 else 0)+∑q∈Q,∑s∈range q,hit z q s := by
    by_cases h : live z
    · rw [if_pos h,le_add_iff_nonneg_right]
      exact sum_nonneg (fun q _ => sum_nonneg (fun s _ => pos z q s))
    · dsimp only [live] at h
      push_neg at h
      obtain ⟨q,hq,s,hs,atQ,bad⟩ := h
      have dead : ¬live z := fun h => h q hq s hs atQ bad
      rw [if_neg dead,zero_add]
      have one : hit z q s=1 := if_pos ⟨atQ,bad⟩
      have sub := single_le_sum (fun v (_ : v∈range q) => pos z q v) hs
      rw [one] at sub
      exact sub.trans (single_le_sum (fun u (_ : u∈Q) => sum_nonneg (fun v _ => pos z u v)) hq)
  have kept : (∑z∈P,if live z then (1:ℝ) else 0)=((clean f S y l t Q B).card:ℝ) := by
    rw [←sum_filter];simp only [sum_const,nsmul_eq_mul,mul_one];rfl
  have count (q s) : (∑z∈P,hit z q s)=if B q s then (X f S y l t q s:ℝ) else 0 := by
    by_cases b : B q s
    · simp only [hit,b,and_true,if_true,←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
    · simp [hit,b]
  have total := sum_le_sum point
  rw [sum_add_distrib,kept,sum_comm] at total
  have swap (q) : (∑z∈P,∑s∈range q,hit z q s)=
      ∑s∈range q,if B q s then (X f S y l t q s:ℝ) else 0 := by rw [sum_comm];simp_rw [count]
  simpa only [sum_const,nsmul_eq_mul,mul_one,swap] using total

theorem parentDebit (f : Form d) (S : Finset Point) (y l t : ℕ) (lp : 0<l)
    (Q : Finset ℕ) (B : ℕ→ℕ→Prop) (O : Prop) (μ : ℝ) {c τ : ℝ} (cp : 0<c) (tp : 0<τ)
    (reference : isRoot f l t → ¬O → c*τ≤μ)
    (ordinary : isRoot f l t → ¬O → μ/2≤((candidates f S y l t).card:ℝ)) :
    (if isRoot f l t ∧ (O ∨ ((clean f S y l t Q B).card:ℝ)<μ/4) then 1/(l:ℝ) else 0)≤
    (if isRoot f l t ∧ O then 1/(l:ℝ) else 0)+
      (4/c)*(1/((l:ℝ)*τ))*(∑q∈Q,∑s∈range q,if B q s then (X f S y l t q s:ℝ) else 0) := by
  let debt : ℝ := ∑q∈Q,∑s∈range q,if B q s then (X f S y l t q s:ℝ) else 0
  have dz : 0≤debt := sum_nonneg (fun q _ => sum_nonneg (fun s _ => by split <;> positivity))
  have ln : (0:ℝ)<l := by exact_mod_cast lp
  let a : ℝ := (4/c)*(1/((l:ℝ)*τ))
  have az : 0≤a := by dsimp [a];positivity
  have pay := mul_nonneg az dz
  change _≤_+a*debt
  by_cases root : isRoot f l t
  · by_cases own : O
    · simpa only [root,own,true_or,true_and,if_true,le_add_iff_nonneg_right] using pay
    · simp only [root,own,false_or,and_false,true_and,if_false,zero_add]
      split
      next low =>
        have ord := ordinary root own
        have loss := lost f S y l t Q B
        change _≤_+debt at loss
        have amount : c*τ/4≤debt := by linarith only [reference root own,ord,low,loss]
        have eq : a*(c*τ/4)=1/(l:ℝ) := by dsimp only [a];field_simp [cp.ne',tp.ne',ln.ne'] <;> ring
        exact eq.symm.le.trans (mul_le_mul_of_nonneg_left amount az)
      next => exact pay
  · simpa only [root,false_and,if_false,zero_add] using pay

def residueEnv {E : Type*} (p : Law E) (q : ℕ) (qp : 0<q) :=
  joint p (fun _ => SignedPhases.uniform q qp)
def coeffAt {E F : Type*} (c : E→Law F) (z : Tape E ℕ) := c z.1

theorem residueSum {E F : Type*} (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (h : ℕ→Tape E F→ℝ) :
    (q:ℝ)*(joint (residueEnv p q qp) (coeffAt c)).mean (fun z => h z.1.2 ⟨z.1.1,z.2⟩)=
    ∑s∈range q,(joint p c).mean (h s) := by
  have rp : (q:ℝ)≠0 := by exact_mod_cast qp.ne'
  rw [jointMean,residueEnv,jointMean,←p.mean_scale]
  simp_rw [SignedPhases.uniformMean]
  have cancel (g : ℕ→ℝ) : (q:ℝ)*((∑ s∈range q,g s)/q)=∑s∈range q,g s := by field_simp [rp]
  simp_rw [cancel]
  rw [p.mean_sum]
  simp only [coeffAt,jointMean]

/-- An arbitrary correlated bad-child mask is retained during integration.
The variance bound for the rational population is taken under g times a
uniform residue, before conditioning on a field root. -/
theorem incomingAtPrime {E F : Type*} (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (R B : ℕ→Tape E F→Prop) (I : ℕ→Tape E F→ℝ)
    (A : Tape E ℕ→Prop) (T : ℕ→Tape E F→Prop) (U : Tape E ℕ→ℝ)
    {h cap L η V : ℝ} (hz : 0≤h) (cz : 0≤cap) (lz : 0≤L) (vz : 0≤V)
    (iz : ∀s z,0≤I s z) :
    let ν := residueEnv p q qp
    let k := coeffAt c
    let r := fun (z : Tape E ℕ) (w : F) => R z.2 ⟨z.1,w⟩
    let d := density q k r
    let P := fun z => conditioned (k z) (r z)
    (∀z∈ν.support,0≤U z) → (∀z∈ν.support,d z≤h) →
    (∀z∈ν.support,¬A z → 0<d z → ∀w∈(P z).support,¬T z.2 ⟨z.1,w⟩ → I z.2 ⟨z.1,w⟩≤cap) →
    (∀z∈ν.support,¬A z → 0<d z → (P z).prob (fun w => T z.2 ⟨z.1,w⟩)≤η) →
    (∀z∈ν.support,¬A z → 0<d z → (P z).mean (fun w => (I z.2 ⟨z.1,w⟩)^2)≤L^2) →
    (∀z∈ν.support,A z → 0<d z → (P z).mean (fun w => I z.2 ⟨z.1,w⟩)≤V*U z) →
    (∑s∈range q,(joint p c).mean (keep (fun z => R s z ∧ B s z) (I s)))≤
    cap*(∑s∈range q,(joint p c).prob (fun z => R s z ∧ B s z))+
      h*(Real.sqrt η*L+V*(Real.sqrt (ν.prob A)*Real.sqrt (ν.mean (fun z => (U z)^2)))) := by
  intro ν k r _ _ uz dom typical tail moment rat
  let b := fun z : Tape (Tape E ℕ) F => B z.1.2 ⟨z.1.1,z.2⟩
  let t := fun z : Tape (Tape E ℕ) F => T z.1.2 ⟨z.1.1,z.2⟩
  let i := fun z : Tape (Tape E ℕ) F => I z.1.2 ⟨z.1.1,z.2⟩
  have bound := SameFieldMeasure.incomingCharge ν k r (q := (q:ℝ)) (Nat.cast_nonneg _) A b t i U
    hz cz lz vz (fun z => iz _ _) uz dom typical tail moment rat
  have event : (q:ℝ)*(joint ν k).prob (fun z => r z.1 z.2 ∧ b z)=
      ∑s∈range q,(joint p c).prob (fun z => R s z ∧ B s z) :=
    residueSum p c q qp (fun s z => @ite ℝ (R s z ∧ B s z) (Classical.propDecidable _) 1 0)
  have charge : (q:ℝ)*SameFieldMeasure.raw ν k r (keep b i)=
      ∑s∈range q,(joint p c).mean (keep (fun z => R s z ∧ B s z) (I s)) := by
    rw [←residueSum p c q qp]
    apply congrArg ((q:ℝ)*·)
    apply (joint ν k).congr;intro z _
    by_cases hr : R z.1.2 ⟨z.1.1,z.2⟩ <;> by_cases hb : B z.1.2 ⟨z.1.1,z.2⟩ <;>
      simp [keep,b,i,r,hr,hb]
  rwa [event,charge] at bound

end DescendantRecurrence
#print axioms DescendantRecurrence.lost
#print axioms DescendantRecurrence.parentDebit
#print axioms DescendantRecurrence.incomingAtPrime
