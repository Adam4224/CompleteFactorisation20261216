module

public import StrongConcentration

@[expose] public section

/-! Astra 6.2. Conditioning the joint rational and coefficient tape on a
marked root, including empty fibres and exceptional rational environments. -/
noncomputable section
namespace OriginalFieldLaw
open Finset FiniteExpectation
open scoped BigOperators Classical

variable {E F I : Type*}
def keep (A : E→Prop) (f : E→ℝ) (x : E) := if A x then f x else 0

theorem keepSum (p : Law E) (A : E→Prop) (f : E→ℝ) :
    p.mean (keep A f)=∑i∈p.support.filter A,p.weight i*f i := by
  rw [sum_filter]
  apply sum_congr rfl;intro i _;by_cases a : A i <;> simp [keep,a]

theorem eventMass (p : Law E) (A : E→Prop) : p.prob A=∑i∈p.support.filter A,p.weight i := by
  change p.mean (keep A (fun _ => 1))=_
  rw [keepSum];simp only [mul_one]

def conditioned (p : Law E) (A : E→Prop) : Law E :=
  if h : 0<p.prob A then
    Law.normalized (p.support.filter A) p.weight (fun i hi => p.positive i (mem_filter.mp hi).1)
      (by rwa [←eventMass])
  else p

theorem conditionalIntegral (p : Law E) (A : E→Prop) (f : E→ℝ) :
    p.prob A*(conditioned p A).mean f=p.mean (keep A f) := by
  rw [keepSum]
  let S := p.support.filter A
  have total : p.prob A=∑i∈S,p.weight i := eventMass p A
  have wz (i) (hi : i∈S) : 0≤p.weight i := p.positive i (mem_filter.mp hi).1
  by_cases pos : 0<p.prob A
  · rw [conditioned,dif_pos pos]
    change p.prob A*(∑i∈S,(p.weight i/(∑j∈S,p.weight j))*f i)=_
    rw [←total,mul_sum]
    apply sum_congr rfl;intro i _;field_simp [pos.ne']
  · have zero : p.prob A=0 := le_antisymm (le_of_not_gt pos) (total ▸ sum_nonneg wz)
    rw [zero,zero_mul]
    have each := (sum_eq_zero_iff_of_nonneg wz).mp (total.symm.trans zero)
    symm
    exact sum_eq_zero (fun i hi => by rw [each i hi,zero_mul])

abbrev Tape (E F : Type*) := Sigma (fun _ : E => F)

def joint (p : Law E) (c : E→Law F) : Law (Tape E F) where
  support := p.support.sigma (fun e => (c e).support)
  weight z := p.weight z.1*(c z.1).weight z.2
  positive z hz := mul_nonneg (p.positive z.1 (mem_sigma.mp hz).1)
    ((c z.1).positive z.2 (mem_sigma.mp hz).2)
  total := by
    rw [sum_sigma]
    simp only [←mul_sum,Law.total,mul_one]

theorem jointMean (p : Law E) (c : E→Law F) (f : Tape E F→ℝ) :
    (joint p c).mean f=p.mean (fun e => (c e).mean (fun w => f ⟨e,w⟩)) := by
  change (∑z∈p.support.sigma (fun e => (c e).support),p.weight z.1*(c z.1).weight z.2*f z)=_
  rw [sum_sigma];simp only [Law.mean,mul_sum,mul_assoc]

def marked (p : Law E) (c : E→Law F) (R : E→F→Prop) : Law (Tape E F) :=
  conditioned (joint p c) (fun z => R z.1 z.2)

def density (q : ℝ) (c : E→Law F) (R : E→F→Prop) (e : E) := q*(c e).prob (R e)

theorem rootDisintegration (p : Law E) (c : E→Law F) (R : E→F→Prop) (q : ℝ)
    (f : Tape E F→ℝ) :
    p.mean (density q c R)*(marked p c R).mean f =
    p.mean (fun e => density q c R e*(conditioned (c e) (R e)).mean (fun w => f ⟨e,w⟩)) := by
  let j := joint p c
  let A := fun z : Tape E F => R z.1 z.2
  have mass : j.prob A=p.mean (fun e => (c e).prob (R e)) := jointMean p c _
  have num := conditionalIntegral j A f
  rw [jointMean] at num
  have norm : p.mean (density q c R)=q*j.prob A := by rw [mass];exact p.mean_scale _ _
  rw [norm,mul_assoc]
  change q*(j.prob A*(conditioned j A).mean f)=_
  rw [num,←p.mean_scale]
  apply p.congr;intro e _
  rw [density,mul_assoc,conditionalIntegral];rfl

theorem originalMomentFormula (p : Law E) (c : E→Law F) (R : E→F→Prop) (q : ℝ)
    (mass : 0<p.mean (density q c R)) (f : Tape E F→ℝ) :
    (marked p c R).mean f=
    p.mean (fun e => density q c R e*(conditioned (c e) (R e)).mean (fun w => f ⟨e,w⟩)) /
    p.mean (density q c R) := by
  apply (eq_div_iff mass.ne').2
  rw [mul_comm]; exact rootDisintegration p c R q f

/-- The squared rational population is controlled on the exceptional set
using a pre-deletion residual. A bounded total second moment alone would
not give this inequality. -/
theorem rationalEnergy (p : Law E) (A : E→Prop) (U H : E→ℝ) (C : ℝ)
    (uz : ∀e∈p.support,0≤U e)
    (pre : ∀e∈p.support,U e≤C+|H e|) :
    p.mean (keep A (fun e => (U e)^2))≤2*C^2*p.prob A+2*p.mean (fun e => (H e)^2) := by
  rw [Law.prob,←p.mean_scale,←p.mean_scale,←p.mean_add]
  apply p.mono;intro e he
  by_cases a : A e
  · simp only [keep,a,if_true,mul_one]
    have s := pow_le_pow_left₀ (uz e he) (pre e he) 2
    nlinarith only [s,sq_nonneg (C-|H e|),sq_abs (H e)]
  · simp only [keep,a,if_false,mul_zero,zero_add];positivity

theorem exceptionalFirst (p : Law E) (A : E→Prop) (U : E→ℝ) :
    p.mean (keep A U)≤Real.sqrt (p.prob A)*Real.sqrt (p.mean (keep A (fun e => (U e)^2))) := by
  let h := keep A (fun _ => (1:ℝ))
  let v := keep A U
  have eq (e) : h e*v e=v e := by by_cases a : A e <;> simp [h,v,keep,a]
  have hs (e) : (h e)^2=h e := by by_cases a : A e <;> simp [h,keep,a]
  have vs (e) : (v e)^2=keep A (fun e => (U e)^2) e := by by_cases a : A e <;> simp [v,keep,a]
  have b := p.cs h v
  simp only [eq,hs,vs] at b
  exact b

/-- All distinct primitive points can use the positive pair estimate,
including on every exceptional rational fibre. -/
theorem allPairs [DecidableEq I] (p : Law F) (P : Finset I) (f : I→F→ℝ) {a b : ℝ} (bz : 0≤b)
    (score : ∀i∈P,∀w∈p.support,0≤f i w ∧ f i w≤1)
    (first : ∀ i∈P,p.mean (f i)≤a)
    (pair : ∀i∈P,∀j∈P,i≠j → p.mean (fun w => f i w*f j w)≤b) :
    p.mean (fun w => (StrongConcentration.total P f w)^2)≤
      a*(P.card:ℝ)+b*(P.card:ℝ)^2 := by
  have diag (i) (hi : i∈P) : p.mean (fun w => f i w*f i w)≤a*1 :=
    (p.mono (fun w hw => (mul_le_mul_of_nonneg_left (score i hi w hw).2 (score i hi w hw).1).trans_eq (mul_one _))).trans
      ((first i hi).trans_eq (mul_one a).symm)
  have e := StrongConcentration.pairEnergy p P (fun _ => ∅) (fun _ => (1:ℝ)) f a 0 b 1 0
    le_rfl bz le_rfl (fun _ _ => ⟨zero_le_one,le_rfl⟩) diag
    (fun _ _ _ _ _ h => (Finset.notMem_empty _ h).elim)
    (fun i hi j hj ij _ => (pair i hi j hj ij).trans_eq (by ring))
  simpa only [sum_const,nsmul_eq_mul,mul_one,zero_mul,zero_add,add_zero] using e

theorem nonnegativeDensity (c : E→Law F) (R : E→F→Prop) {q : ℝ} (qp : 0≤q) (e : E) :
    0≤density q c R e := by
  apply mul_nonneg qp
  rw [eventMass]
  exact sum_nonneg (fun i hi => (c e).positive i (mem_filter.mp hi).1)

/-- The final denominator is the overall mean under the original joint
marked-root law. The rare-set bound is under the original rational law. -/
theorem originalNormalized (p : Law E) (c : E→Law F) (R : E→F→Prop) {q : ℝ} (qz : 0≤q)
    (A : E→Prop) (U : E→ℝ) (Z : Tape E F→ℝ) {a b G h l g δ : ℝ}
    (az : 0≤a) (bz : 0≤b) (Gz : 0≤G) (lp : 0<l) (gp : 0<g)
    (uz : ∀e∈p.support,0≤U e) (zz : ∀z,0≤Z z) :
    let d := density q c R
    let P := fun e => conditioned (c e) (R e)
    let Y := fun e => (P e).mean (fun w => Z ⟨e,w⟩)
    let Y₂ := fun e => (P e).mean (fun w => (Z ⟨e,w⟩)^2)
    (∀e∈p.support,d e≤h) →
    g≤p.mean (keep (fun e => ¬A e) d) →
    (∀e∈p.support,¬A e → 0<d e → l≤Y e) →
    (∀e∈p.support,¬A e → 0<d e → Y₂ e≤G) →
    (∀e∈p.support,A e → 0<d e → Y₂ e≤a*U e+b*(U e)^2) →
    p.mean (keep A (fun e => (U e)^2))≤δ →
    let j := marked p c R
    let μ := j.mean Z
    0<μ ∧ j.mean (fun z => (Z z/μ)^2)≤
      (h*(G+a*(Real.sqrt (p.prob A)*Real.sqrt δ)+b*δ))*h/(l*g)^2 := by
  intro d P Y Y₂ dom goodMass first regular exceptional energy j μ
  let m := p.mean d
  let m₁ := p.mean (fun e => d e*Y e)
  let m₂ := p.mean (fun e => d e*Y₂ e)
  let V := keep A (fun e => (U e)^2)
  let V₁ := keep A U
  let T := Real.sqrt (p.prob A)*Real.sqrt δ
  let bound := h*(G+a*T+b*δ)
  have dz (e) : 0≤d e := nonnegativeDensity c R qz e
  have ml : g≤m := goodMass.trans (p.mono (fun e _ => by
    by_cases a : A e <;> simp [keep,a,dz e]))
  have mp : 0<m := gp.trans_le ml
  have mh : m≤h := (p.mono dom).trans_eq (p.mean_const h)
  have hz : 0≤h := (mp.trans_le mh).le
  have interval := (exceptionalFirst p A U).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt energy) (Real.sqrt_nonneg _))
  have l₁ : l*g≤m₁ := by
    apply (mul_le_mul_of_nonneg_left goodMass lp.le).trans
    rw [←p.mean_scale];apply p.mono;intro e he
    by_cases ea : A e
    · simp only [keep,ea,not_true_eq_false,if_false,mul_zero]
      exact mul_nonneg (dz e) ((P e).mean_nonneg (fun w _ => zz ⟨e,w⟩))
    · simp only [keep,ea,not_false_eq_true,if_true]
      rcases (dz e).eq_or_lt with de|de
      · rw [←de,mul_zero,zero_mul]
      · exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (first e he ea de) (dz e))
  have p₁ : 0<m₁ := (mul_pos lp gp).trans_le l₁
  have upper : m₂≤bound := by
    have per (e) (he : e∈p.support) :
        d e*Y₂ e ≤ h*(G+a*V₁ e+b*V e) := by
      have yz : 0≤Y₂ e := (P e).mean_nonneg (fun w _ => sq_nonneg _)
      have vz : 0≤V₁ e := by by_cases ea : A e <;> simp [V₁,keep,ea,uz e he]
      have vs : 0≤V e := by by_cases ea : A e <;> simp [V,keep,ea,sq_nonneg]
      rcases (dz e).eq_or_lt with de|de
      · rw [←de,zero_mul];positivity
      apply mul_le_mul (dom e he) _ yz hz
      by_cases ea : A e
      · have be := exceptional e he ea de
        simp only [V₁,V,keep,ea,if_true]
        linarith only [be,Gz]
      · simpa only [V₁,V,keep,ea,if_false,mul_zero,add_zero] using regular e he ea de
    have upperSum := p.mono per
    change m₂≤p.mean (fun e => h*(G+a*V₁ e+b*V e)) at upperSum
    rw [p.mean_scale,p.mean_add,p.mean_add,p.mean_const,p.mean_scale,p.mean_scale] at upperSum
    exact upperSum.trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_left interval az) _)
      (mul_le_mul_of_nonneg_left energy bz)) hz)
  have m₂z : 0≤m₂ := p.mean_nonneg (fun e _ => mul_nonneg (dz e)
    ((P e).mean_nonneg (fun w _ => sq_nonneg _)))
  have boundz := m₂z.trans upper
  have firstId : μ=m₁/m := originalMomentFormula p c R q mp Z
  have secondId : j.mean (fun z => (Z z)^2)=m₂/m :=
    originalMomentFormula p c R q mp _
  have μp := (div_pos p₁ mp)
  refine ⟨firstId ▸ μp,?_⟩
  have scale : j.mean (fun z => (Z z/μ)^2)=j.mean (fun z => (Z z)^2)/μ^2 := by
    simp only [div_pow,Law.mean,←mul_div_assoc,←sum_div]
  rw [scale,secondId,firstId,show m₂/m/(m₁/m)^2=m₂*m/m₁^2 by field_simp [mp.ne',p₁.ne']]
  apply (div_le_div_of_nonneg_right (mul_le_mul upper mh mp.le boundz) (sq_nonneg m₁)).trans
  exact div_le_div_of_nonneg_left (mul_nonneg boundz hz) (sq_pos_of_pos (mul_pos lp gp))
    (pow_le_pow_left₀ (mul_pos lp gp).le l₁ 2)

theorem integratedTail (p : Law E) (c : E→Law F) (R : E→F→Prop) {q : ℝ} (qz : 0≤q)
    (A : E→Prop) (Z : Tape E F→ℝ) {h η : ℝ} (ez : 0≤η) :
    let d := density q c R
    let m := p.mean d
    let P := fun e => conditioned (c e) (R e)
    let μ := fun e => (P e).mean (fun w => Z ⟨e,w⟩)
    let T := fun z : Tape E F => μ z.1/2 < |Z z-μ z.1|
    0<m → (∀e∈p.support,d e≤h) →
    (∀e∈p.support,¬A e → 0<d e → (P e).prob (fun w => T ⟨e,w⟩)≤η) →
    (marked p c R).prob T≤η+h*p.prob A/m := by
  intro d m P μ T mp dom good
  let f := fun z : Tape E F => if T z then (1:ℝ) else 0
  let a := fun e => (P e).prob (fun w => T ⟨e,w⟩)
  have dz (e) : 0≤d e := nonnegativeDensity c R qz e
  have one (e) : a e≤1 := by
    apply ((P e).mono (g := fun _ => 1) _).trans_eq ((P e).mean_const 1)
    intro w _;dsimp only [T];split <;> norm_num
  have inc (e) (he : e∈p.support) :
      d e*a e≤η*d e+h*(if A e then 1 else 0) := by
    by_cases ea : A e
    · rw [if_pos ea,mul_one]
      have b := (mul_le_mul_of_nonneg_left (one e) (dz e)).trans_eq (mul_one _)
      linarith only [b,dom e he,mul_nonneg ez (dz e)]
    · rw [if_neg ea,mul_zero,add_zero,mul_comm η]
      rcases (dz e).eq_or_lt with de|de
      · rw [←de,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (good e he ea de) (dz e)
  have b := p.mono inc
  rw [p.mean_add,p.mean_scale,p.mean_scale] at b
  change p.mean (fun e => d e*a e)≤η*m+h*p.prob A at b
  change (marked p c R).mean f≤_
  rw [originalMomentFormula p c R q mp f]
  change p.mean (fun e => d e*a e)/m≤_
  exact (div_le_div_of_nonneg_right b mp.le).trans_eq (by rw [add_div,mul_div_cancel_right₀ _ mp.ne'])

/-- Apply the exceptional integration to the sum of the actual point tests.
The two-point upper bound is required on all admissible rational fibres.
The strong normalized second moment is required only on the good ones. -/
theorem pointCount [DecidableEq I] (p : Law E) (c : E→Law F) (R : E→F→Prop)
    {q : ℝ} (qz : 0≤q) (A : E→Prop) (P : E→Finset I) (f : E→I→F→ℝ)
    (H : E→ℝ) {m mlo mhi l a b K h g C : ℝ}
    (mp : 0<m) (mlp : 0<mlo) (lp : 0<l) (az : 0≤a) (bz : 0≤b) (kz : 0≤K) (gp : 0<g)
    (test : ∀e i w,0≤f e i w ∧ f e i w≤1) :
    let Z := fun z : Tape E F => StrongConcentration.total (P z.1) (f z.1) z.2
    let U := fun e => ((P e).card:ℝ)/m
    let d := density q c R
    let Fₑ := fun e => conditioned (c e) (R e)
    let δ := 2*C^2*p.prob A+2*p.mean (fun e => (H e)^2)
    (∀e∈p.support,d e≤h) → g≤p.mean (keep (fun e => ¬A e) d) →
    (∀e∈p.support,U e≤C+|H e|) →
    (∀e∈p.support,∀i∈P e,0<d e → (Fₑ e).mean (f e i)≤a) →
    (∀e∈p.support,∀i∈P e,∀j∈P e,i≠j → 0<d e →
      (Fₑ e).mean (fun w => f e i w*f e j w)≤b) →
    (∀e∈p.support,¬A e → 0<d e → mlo≤((P e).card:ℝ) ∧ ((P e).card:ℝ)≤mhi) →
    (∀e∈p.support,¬A e → 0<d e → ∀i∈P e,l≤(Fₑ e).mean (f e i)) →
    (∀e∈p.support,¬A e → 0<d e →
      let μ := (Fₑ e).mean (fun w => Z ⟨e,w⟩)
      (Fₑ e).mean (fun w => (Z ⟨e,w⟩/μ)^2)≤K) →
    let j := marked p c R
    let μ := j.mean Z
    0<μ ∧ j.mean (fun z => (Z z/μ)^2) ≤
       (h*(K*(a*mhi)^2+(a*m)*(Real.sqrt (p.prob A)*Real.sqrt δ)+(b*m^2)*δ))*h/((l*mlo)*g)^2 := by
  intro Z U d Fₑ δ dom mass pre first pair goodCount lower normalized j μ
  have uz (e) (_ : e∈p.support) : 0≤U e := div_nonneg (Nat.cast_nonneg _) mp.le
  have zz (z) : 0≤Z z := sum_nonneg (fun i _ => (test _ i _).1)
  have bounds (e) (he : e∈p.support) (ea : ¬A e) (dp : 0<d e) :
      l*mlo≤(Fₑ e).mean (fun w => Z ⟨e,w⟩) ∧
      (Fₑ e).mean (fun w => Z ⟨e,w⟩)≤a*mhi := by
    change _≤(Fₑ e).mean (fun w => ∑i∈P e,f e i w) ∧ _
    rw [(Fₑ e).mean_sum]
    have low := sum_le_sum (lower e he ea dp)
    have high := sum_le_sum (s := P e) (fun i hi => first e he i hi dp)
    simp only [sum_const,nsmul_eq_mul] at low high
    constructor
    · exact (mul_le_mul_of_nonneg_left (goodCount e he ea dp).1 lp.le).trans ((mul_comm _ _).le.trans low)
    · change (Fₑ e).mean (fun w => ∑i∈P e,f e i w)≤_
      rw [(Fₑ e).mean_sum]
      exact high.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (goodCount e he ea dp).2 az))
  apply originalNormalized p c R qz A U Z (mul_nonneg az mp.le) (mul_nonneg bz (sq_nonneg _))
    (mul_nonneg kz (sq_nonneg _)) (mul_pos lp mlp) gp uz zz dom mass
    (fun e he ea dp => (bounds e he ea dp).1)
  · intro e he ea dp
    let v := (Fₑ e).mean (fun w => Z ⟨e,w⟩)
    obtain ⟨bl,bu⟩ := bounds e he ea dp
    have vp : 0<v := (mul_pos lp mlp).trans_le bl
    have norm := normalized e he ea dp
    have res : (Fₑ e).mean (fun w => (Z ⟨e,w⟩/v)^2)=(Fₑ e).mean (fun w => (Z ⟨e,w⟩)^2)/v^2 := by
      simp only [div_pow,Law.mean,←mul_div_assoc,←sum_div]
    change (Fₑ e).mean (fun w => (Z ⟨e,w⟩/v)^2)≤K at norm
    rw [res] at norm
    exact ((div_le_iff₀ (sq_pos_of_pos vp)).mp norm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le bu 2) kz)
  · intro e he _ de
    have bound := allPairs (Fₑ e) (P e) (f e) bz (fun i _ w _ => test e i w)
      (fun i hi => first e he i hi de) (fun i hi j hj ij => pair e he i hi j hj ij de)
    apply bound.trans_eq
    dsimp only [U];field_simp [mp.ne']
  · exact rationalEnergy p A U H C uz pre

end OriginalFieldLaw
#print axioms OriginalFieldLaw.rootDisintegration
#print axioms OriginalFieldLaw.originalMomentFormula
#print axioms OriginalFieldLaw.rationalEnergy
#print axioms OriginalFieldLaw.allPairs
#print axioms OriginalFieldLaw.originalNormalized
#print axioms OriginalFieldLaw.integratedTail
#print axioms OriginalFieldLaw.pointCount
