module

public import FiniteRealizedTail

@[expose] public section

/-! Astra 6.2. Integrate a local realized tail over the original rooted finite
field law, debiting the full marked mass of exceptional addresses. -/
noncomputable section
namespace FiniteRealizedTail
open FiniteExpectation OriginalFieldLaw
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

private theorem probAtMostOne {Ω : Type*} (P : Law Ω) (B : Ω→Prop) : P.prob B≤1 :=
  (P.mono (f:=fun x=>if B x then 1 else 0) (g:=fun _=>1)
    (fun x _=>by split <;> norm_num)).trans_eq (P.mean_const 1)

theorem rareOrBound {Ω : Type*} (P : Law Ω) (B : Ω→Prop) (rare : Prop) {tail : ℝ}
    (tail0 : 0≤tail) (good : ¬rare → P.prob B≤tail) :
    P.prob B≤(if rare then 1 else 0)+tail := by
  by_cases h : rare
  · rw [if_pos h]
    exact (probAtMostOne P B).trans (le_add_of_nonneg_right tail0)
  · simpa only [if_neg h,zero_add] using good h

/-- The denominator is the actual total root mass, and setup is a second
restriction of this same law. No sampling independence is needed. Zero
root weight needs no local estimate. The accepted statement leaves its
retained mass on the left so that zero acceptance is permitted. -/
theorem rootedMixture {E W : Type*} (p : Law E) (c : E→Law W) (R A : E→W→Prop)
    (rare : E→Prop) (Z err : Tape E W→ℝ) {q a k : ℝ} (q0 : 0≤q) (a0 : 0≤a) (k0 : 0≤k)
    (err0 : ∀z,0≤err z) (mass : 0<p.mean (density q c R)) :
    let J := marked p c R
    let P := fun e=>conditioned (c e) (R e)
    let setup := fun z : Tape E W=>A z.1 z.2
    let K := conditioned J setup
    let μ := fun e=>(P e).mean (fun x=>Z ⟨e,x⟩)
    let ν := fun e=>(conditioned (P e) (A e)).mean (fun x=>Z ⟨e,x⟩)
    let cap := J.prob (fun z=>rare z.1)+a+k*J.mean err
    (∀e∈p.support,¬rare e → 0<density q c R e →
      (P e).prob (fun x=>failure (1/3) (μ e) (Z ⟨e,x⟩))≤
        a+k*(P e).mean (fun x=>err ⟨e,x⟩)) →
    (∀e∈p.support,¬rare e → 0<density q c R e →
      0≤μ e ∧ |ν e-μ e|≤μ e/9) →
    J.prob (fun z=>failure (1/2) (μ z.1) (Z z))≤cap ∧
      J.prob setup*K.prob (fun z=>failure (1/2) (ν z.1) (Z z))≤cap := by
  intro J P setup K μ ν cap localBound shift
  let T := fun z : Tape E W=>(if rare z.1 then (1:ℝ) else 0)+a+k*err z
  have meanT : J.mean T=cap := by
    change J.mean (fun z=>((if rare z.1 then (1:ℝ) else 0)+a)+k*err z)=cap
    rw [J.mean_add,J.mean_add,J.mean_const,J.mean_scale]
    rfl
  have fibreT (e : E) : (P e).mean (fun x=>T ⟨e,x⟩)=(if rare e then 1 else 0)+a+k*(P e).mean (fun x=>err ⟨e,x⟩) := by
    change (P e).mean (fun x=>((if rare e then (1:ℝ) else 0)+a)+k*err ⟨e,x⟩)=_
    rw [(P e).mean_add,(P e).mean_const,(P e).mean_scale]
  have fibrePrice (e : E) : 0≤a+k*(P e).mean (fun x=>err ⟨e,x⟩) :=
    add_nonneg a0 (mul_nonneg k0 ((P e).mean_nonneg (fun x _=>err0 ⟨e,x⟩)))
  have integrate (F : Tape E W→ℝ)
      (bounds : ∀e∈p.support,0<density q c R e →
        (P e).mean (fun x=>F ⟨e,x⟩)≤(P e).mean (fun x=>T ⟨e,x⟩)) :
      J.mean F≤cap := by
    rw [←meanT]
    change (marked p c R).mean F≤(marked p c R).mean T
    rw [originalMomentFormula p c R q mass F,originalMomentFormula p c R q mass T]
    apply div_le_div_of_nonneg_right _ mass.le
    apply p.mono
    intro e he
    rcases (nonnegativeDensity c R q0 e).eq_or_lt with zero | pos
    · rw [←zero,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (bounds e he pos) pos.le
  let F := fun z : Tape E W=>if failure (1/2) (μ z.1) (Z z) then (1:ℝ) else 0
  have mainRaw : J.mean F≤cap := by
    apply integrate
    intro e he pos
    rw [fibreT]
    rw [add_assoc]
    change (P e).prob (fun x=>failure (1/2) (μ e) (Z ⟨e,x⟩))≤_
    apply rareOrBound (P e) _ (rare e) (fibrePrice e)
    intro notrare
    let B := fun x=>failure (1/3) (μ e) (Z ⟨e,x⟩)
    refine ((P e).mono (g:=fun x=>if B x then 1 else 0) ?_).trans (localBound e he notrare pos)
    intro x _
    change (if failure (1/2) (μ e) (Z ⟨e,x⟩) then 1 else 0)≤(if B x then 1 else 0)
    by_cases f : failure (1/2) (μ e) (Z ⟨e,x⟩)
    · have g : B x := by
        rcases f with f|f
        · exact Or.inl f
        · have m0 := (shift e he notrare pos).1
          exact Or.inr (by linarith only [m0,f])
      simp only [f,g,if_true,le_refl]
    · rw [if_neg f]
      split <;> norm_num
  let G := fun z : Tape E W=>if failure (1/2) (ν z.1) (Z z) then (1:ℝ) else 0
  refine ⟨mainRaw,?_⟩
  change J.prob setup*(conditioned J setup).mean G≤cap
  rw [conditionalIntegral]
  apply integrate
  intro e he pos
  rw [fibreT]
  by_cases bad : rare e
  · rw [if_pos bad]
    rw [add_assoc]
    refine (((P e).mono (g:=fun _=>1) ?_).trans_eq ((P e).mean_const 1)).trans ?_
    · intro x _
      change (if A e x then (if failure (1/2) (ν e) (Z ⟨e,x⟩) then 1 else 0) else 0)≤(1:ℝ)
      split <;> first | split <;> norm_num | norm_num
    · exact le_add_of_nonneg_right (fibrePrice e)
  · rw [if_neg bad,zero_add]
    change (P e).mean (keep (A e) (fun x=>if failure (1/2) (ν e) (Z ⟨e,x⟩) then 1 else 0))≤_
    rw [←conditionalIntegral]
    exact (accepted (P e) (A e) (fun x=>Z ⟨e,x⟩) (shift e he bad pos).1
      (shift e he bad pos).2).trans (localBound e he bad pos)

end FiniteRealizedTail
#print axioms FiniteRealizedTail.rareOrBound
#print axioms FiniteRealizedTail.rootedMixture
