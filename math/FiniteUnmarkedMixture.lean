module

public import FiniteRealizedLabelMix

@[expose] public section

/-! Astra 6.2. The same finite rare/sufficient argument on an unmarked
word law. Exhaustion is part of each coefficient law supplied here. -/
noncomputable section
namespace FiniteRealizedTail
open FiniteExpectation OriginalFieldLaw Finset
open scoped Classical
set_option maxHeartbeats 5100000
set_option maxRecDepth 18000
set_option linter.hashCommand false

private theorem probAll {Ω : Type*} (P : Law Ω) : P.prob (fun _=>True)=1 := by
  unfold Law.prob
  simp only [if_true,Law.mean_const]

theorem conditionedAll {Ω : Type*} (P : Law Ω) : conditioned P (fun _=>True)=P := by
  have all : 0<P.prob (fun _=>True) := (probAll P).symm ▸ zero_lt_one
  unfold conditioned
  rw [dif_pos all]
  have filtration : P.support.filter (fun _=>True)=P.support := by simp
  cases P with
  | mk S w hz tot =>
    simp [Law.normalized,tot]

theorem unmarkedMixture {E W : Type*} (p : Law E) (c : E→Law W) (A : E→W→Prop)
    (rare : E→Prop) (Z err : Tape E W→ℝ) {a k : ℝ} (a0 : 0≤a) (k0 : 0≤k)
    (err0 : ∀z,0≤err z) :
    let J := joint p c
    let setup := fun z : Tape E W=>A z.1 z.2
    let K := conditioned J setup
    let μ := fun e=>(c e).mean (fun x=>Z ⟨e,x⟩)
    let ν := fun e=>(conditioned (c e) (A e)).mean (fun x=>Z ⟨e,x⟩)
    let cap := J.prob (fun z=>rare z.1)+a+k*J.mean err
    (∀e∈p.support,¬rare e →
      (c e).prob (fun x=>failure (1/3) (μ e) (Z ⟨e,x⟩))≤
        a+k*(c e).mean (fun x=>err ⟨e,x⟩)) →
    (∀e∈p.support,¬rare e → 0≤μ e ∧ |ν e-μ e|≤μ e/9) →
    J.prob (fun z=>failure (1/2) (μ z.1) (Z z))≤cap ∧
      J.prob setup*K.prob (fun z=>failure (1/2) (ν z.1) (Z z))≤cap := by
  intro J setup K μ ν cap localTail shift
  let R := fun (_ : E) (_ : W)=>True
  have id : density (1:ℝ) c R=fun _=>1 := by
    funext e
    change (1:ℝ)*(c e).prob (fun _=>True)=1
    rw [probAll,one_mul]
  have mass : 0<p.mean (density (1:ℝ) c R) := by
    rw [id,Law.mean_const]
    exact zero_lt_one
  have h := rootedMixture p c R A rare Z err zero_le_one a0 k0 err0 mass
  dsimp only [R] at h
  simp only [marked,conditionedAll] at h
  exact h (fun e he hr _=>localTail e he hr) (fun e he hr _=>shift e he hr)

theorem unmarkedLabelMixture {E W : Type*} (p : Law E) (c : E→Law W) (A : E→W→Prop)
    (rare : E→Prop) (raw kept : E→ℝ) (err : Tape E W→ℝ) (u k : ℝ) :
    let J := joint p c
    let setup := fun z : Tape E W=>A z.1 z.2
    let cap := u*J.prob (fun z=>rare z.1)+k*J.mean err
    (∀e∈p.support,
      let bound := (if rare e then u else 0)+k*(c e).mean (fun x=>err ⟨e,x⟩)
      raw e≤bound ∧ (c e).prob (A e)*kept e≤bound) →
    J.mean (fun z=>raw z.1)≤cap ∧
      J.prob setup*(conditioned J setup).mean (fun z=>kept z.1)≤cap := by
  intro J setup cap localBound
  let R := fun (_ : E) (_ : W)=>True
  have id : density (1:ℝ) c R=fun _=>1 := by
    funext e
    change (1:ℝ)*(c e).prob (fun _=>True)=1
    rw [probAll,one_mul]
  have mass : 0<p.mean (density (1:ℝ) c R) := by
    rw [id,Law.mean_const]
    exact zero_lt_one
  have h := labelMixture p c R A rare raw kept err u k zero_le_one mass
  dsimp only [R] at h
  simp only [marked,conditionedAll] at h
  exact h (fun e he _=>localBound e he)

end FiniteRealizedTail
set_option linter.hashCommand false in
#print axioms FiniteRealizedTail.unmarkedMixture
set_option linter.hashCommand false in
#print axioms FiniteRealizedTail.unmarkedLabelMixture
