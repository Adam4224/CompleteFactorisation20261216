module

public import FiniteRealizedMixture

@[expose] public section

/-! Astra 6.2. Average labelwise realized variance with the true root and
setup weights, using the same finite original coefficient law. -/
noncomputable section
namespace FiniteRealizedTail
open FiniteExpectation OriginalFieldLaw
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option linter.hashCommand false

theorem labelMixture {E W : Type*} (p : Law E) (c : E→Law W) (R A : E→W→Prop)
    (rare : E→Prop) (raw kept : E→ℝ) (err : Tape E W→ℝ) (u k : ℝ) {q : ℝ} (q0 : 0≤q)
    (mass : 0<p.mean (density q c R)) :
    let J := marked p c R
    let P := fun e=>conditioned (c e) (R e)
    let setup := fun z : Tape E W=>A z.1 z.2
    let cap := u*J.prob (fun z=>rare z.1)+k*J.mean err
    (∀e∈p.support,0<density q c R e →
      let bound := (if rare e then u else 0)+k*(P e).mean (fun x=>err ⟨e,x⟩)
      raw e≤bound ∧ (P e).prob (A e)*kept e≤bound) →
    J.mean (fun z=>raw z.1)≤cap ∧
      J.prob setup*(conditioned J setup).mean (fun z=>kept z.1)≤cap := by
  intro J P setup cap localBound
  let T := fun z : Tape E W=>(if rare z.1 then u else 0)+k*err z
  have one (e : E) : (if rare e then u else 0)=u*(if rare e then 1 else 0) := by
    split <;> simp
  have meanT : J.mean T=cap := by
    change J.mean (fun z=>(if rare z.1 then u else 0)+k*err z)=cap
    simp_rw [one]
    rw [J.mean_add,J.mean_scale,J.mean_scale]
    rfl
  have fibreT (e : E) : (P e).mean (fun x=>T ⟨e,x⟩)=(if rare e then u else 0)+k*(P e).mean (fun x=>err ⟨e,x⟩) := by
    change (P e).mean (fun x=>(if rare e then u else 0)+k*err ⟨e,x⟩)=_
    rw [(P e).mean_add,(P e).mean_const,(P e).mean_scale]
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
  constructor
  · apply integrate
    intro e he pos
    change (P e).mean (fun _=>raw e)≤(P e).mean (fun x=>T ⟨e,x⟩)
    rw [fibreT,(P e).mean_const]
    exact (localBound e he pos).1
  · rw [conditionalIntegral]
    apply integrate
    intro e he pos
    rw [fibreT]
    have eA : (fun x=>keep setup (fun z=>kept z.1) ⟨e,x⟩)=
        fun x=>(kept e)*(if A e x then 1 else 0) := by
      funext x
      change (if A e x then kept e else 0)=_
      split <;> simp
    rw [eA,(P e).mean_scale,mul_comm]
    exact (localBound e he pos).2

end FiniteRealizedTail
set_option linter.hashCommand false in
#print axioms FiniteRealizedTail.labelMixture
