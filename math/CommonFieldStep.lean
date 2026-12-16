module

public import DescendantRecurrence

@[expose] public section

/-! Astra 6.2. Sum of the parent debits from actual evaluation incidences.
All bad-child indicators and all band tests use the same sampled form. -/
noncomputable section
namespace CommonFieldStep
open Finset FieldIncidences DescendantRecurrence FiniteExpectation OriginalFieldLaw
open scoped BigOperators Classical

def sumLabels (J : Finset ℕ) (f : ℕ→ℕ→ℝ) := ∑l∈J,∑t∈range l,f l t
theorem labels (J : Finset ℕ) (f : ℕ→ℕ→ℝ) :
    (∑z∈J.sigma (fun l => range l),f z.1 z.2)=sumLabels J f := sum_sigma ..
theorem mono (J : Finset ℕ) (f g : ℕ→ℕ→ℝ) (per : ∀l∈J,∀t∈range l,f l t≤g l t) :
    sumLabels J f≤sumLabels J g := sum_le_sum (fun l hl => sum_le_sum (per l hl))
theorem exchange (J Q : Finset ℕ) (g : ℕ→ℕ→ℕ→ℕ→ℝ) :
    sumLabels J (fun l t => sumLabels Q (g l t))=
    sumLabels Q (fun q s => sumLabels J (fun l t => g l t q s)) := by
  simp_rw [←labels];exact sum_comm
theorem linear (J : Finset ℕ) (f g : ℕ→ℕ→ℝ) (a : ℝ) :
    sumLabels J (fun l t => f l t+a*g l t)=sumLabels J f+a*sumLabels J g := by
  simp only [sumLabels,sum_add_distrib,mul_sum]
theorem scaleLabels (J : Finset ℕ) (f : ℕ→ℕ→ℝ) (a : ℝ) :
    a*sumLabels J f=sumLabels J (fun l t => a*f l t) := by simp only [sumLabels,mul_sum]

def bandScore (f : Form d) (S : Finset Point) (J : Finset ℕ) (y q s : ℕ) (T : ℝ) (c : ℕ→ℝ) :=
  ∑z∈incoming f S q s,ScalarPopulations.marked y J (fun l => 1/(T*c l)) (norm f z/q)

def own (f : Form d) (J : Finset ℕ) (O : ℕ→ℕ→Prop) :=
  sumLabels J (fun l t => if isRoot f l t ∧ O l t then 1/(l:ℝ) else 0)
def active (f : Form d) (S : Finset Point) (J Q : Finset ℕ) (y : ℕ) (O B : ℕ→ℕ→Prop)
    (μ : ℕ→ℕ→ℝ) :=
  own f J (fun l t => O l t ∨ ((clean f S y l t Q B).card:ℝ)<μ l t/4)

theorem bandDebit (f : Form d) (S : Finset Point) (J Q : Finset ℕ) (y : ℕ)
    (O B : ℕ→ℕ→Prop) (μ : ℕ→ℕ→ℝ) {c₀ T : ℝ} (c : ℕ→ℝ) (c₀p : 0<c₀) (Tp : 0<T)
    (lp : ∀l∈J,0<l) (cp : ∀l∈J,0<c l) (prime : ∀q∈Q,q.Prime) :
    let τ := fun l : ℕ => T*c l/l
    (∀l∈J,∀t∈range l,isRoot f l t → ¬O l t → c₀*τ l≤μ l t) →
    (∀l∈J,∀t∈range l,isRoot f l t → ¬O l t → μ l t/2≤((candidates f S y l t).card:ℝ)) →
    active f S J Q y O B μ≤own f J O+(4/c₀)*
      sumLabels Q (fun q s => if isRoot f q s ∧ B q s then bandScore f S J y q s T c else 0) := by
  intro τ reference ordinary
  let a (l : ℕ) := 1/((l:ℝ)*τ l)
  let raw (l t q s) : ℝ := if B q s then X f S y l t q s else 0
  let charge (l t q s) := a l*raw l t q s
  let base (l t) : ℝ := if isRoot f l t ∧ O l t then 1/(l:ℝ) else 0
  have one (l) (hl : l∈J) (t) (ht : t∈range l) := parentDebit f S y l t (lp l hl) Q B (O l t) (μ l t)
    c₀p (show 0<τ l from div_pos (mul_pos Tp (cp l hl)) (Nat.cast_pos.mpr (lp l hl))) (reference l hl t ht) (ordinary l hl t ht)
  have summed : active f S J Q y O B μ≤
      sumLabels J (fun l t => base l t+(4/c₀)*sumLabels Q (charge l t)) := by
    apply mono;intro l hl t ht
    have eq : (4/c₀)*a l*sumLabels Q (raw l t)=(4/c₀)*sumLabels Q (charge l t) := by
      rw [mul_assoc,scaleLabels]
    rw [←eq]
    by_cases rt : isRoot f l t <;> by_cases ow : O l t <;>
      by_cases loss : ((clean f S y l t Q B).card:ℝ)<μ l t/4 <;>
      simpa [base,a,raw,sumLabels,rt,ow,loss] using one l hl t ht
  rw [linear,exchange] at summed
  apply summed.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mono;intro q hq s _
  haveI : Fact q.Prime := ⟨prime q hq⟩
  by_cases b : B q s
  · have weighted := weightedIncoming f S J y q s T c Tp.le (fun l hl => (cp l hl).le) lp
    change sumLabels J (fun l t => a l*(X f S y l t q s:ℝ))≤bandScore f S J y q s T c at weighted
    simp only [charge,raw,b,if_true,and_true]
    split
    · exact weighted
    next absent =>
      have empty : incoming f S q s=∅ := eq_empty_iff_forall_notMem.mpr (fun _ hx => absent (childRoot f S s hx))
      simpa only [bandScore,empty,sum_empty] using weighted
  · simp [charge,raw,b,sumLabels]

theorem meanLabels {Ω : Type*} (p : Law Ω) (Q : Finset ℕ) (h : ℕ→ℕ→Ω→ℝ) :
    p.mean (fun w => sumLabels Q (fun q s => h q s w))=sumLabels Q (fun q s => p.mean (h q s)) := by
  simp only [sumLabels,p.mean_sum]

/-- All bands of the current level are evaluated on this one tape. The
input per prime is supplied by incomingAtPrime, with the reciprocal q
in its cap and error. -/
theorem integrate {Ω J : Type*} (p : Law Ω) (bands : Finset J) (Q : Finset ℕ)
    (a o : J→Ω→ℝ) (root bad : ℕ→ℕ→Ω→Prop) (v : J→ℕ→ℕ→Ω→ℝ)
    {β K err : ℝ} (βz : 0≤β)
    (per : ∀w∈p.support,∀j∈bands,a j w≤o j w+β*sumLabels Q
      (fun q s => keep (fun x => root q s x ∧ bad q s x) (v j q s) w))
    (incoming : ∀q∈Q,(∑s∈range q,p.mean (keep (fun w => root q s w ∧ bad q s w)
      (fun w => ∑j∈bands,v j q s w)))≤
      (K/(q:ℝ))*(∑s∈range q,p.prob (fun w => root q s w ∧ bad q s w))+err/q) :
    p.mean (fun w => ∑j∈bands,a j w)≤p.mean (fun w => ∑j∈bands,o j w)+
      β*(K*(∑q∈Q,(1/(q:ℝ))*(∑s∈range q,p.prob (fun w => root q s w ∧ bad q s w)))+
      err*(∑q∈Q,1/(q:ℝ))) := by
  let mask := fun q s => fun w => root q s w ∧ bad q s w
  let total := fun q s w => ∑j∈bands,v j q s w
  have exchangeBand (w : Ω) :
      (∑j∈bands,sumLabels Q (fun q s => keep (mask q s) (v j q s) w))=
      sumLabels Q (fun q s => keep (mask q s) (total q s) w) := by
    simp only [←labels];rw [sum_comm]
    apply sum_congr rfl;intro u _
    by_cases selected : mask u.1 u.2 w <;> simp [keep,selected,total]
  have bound := p.mono (fun w hw => sum_le_sum (per w hw))
  change p.mean (fun w => ∑j∈bands,a j w)≤
    p.mean (fun w => ∑j∈bands,(o j w+β*sumLabels Q (fun q s => keep (mask q s) (v j q s) w))) at bound
  simp only [sum_add_distrib,←mul_sum,exchangeBand,p.mean_add,p.mean_scale] at bound
  rw [meanLabels] at bound
  apply bound.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ βz
  apply (sum_le_sum incoming).trans_eq
  simp only [sum_add_distrib,mul_sum,div_eq_mul_inv,one_mul,mul_assoc]

theorem combine {activeMass ownMass copied E E' tail gaussian arithmetic K β err H : ℝ}
    (debit : activeMass≤ownMass+β*(K*E'+err*H))
    (split : E≤activeMass+copied) (pass : copied≤E')
    (own : ownMass≤K*(tail+gaussian+arithmetic))
    (price : β*err*H≤K*(tail+gaussian+arithmetic))
    (child : 0≤E') (errors : 0≤tail+gaussian+arithmetic)
    (Kz : 0≤K) (βz : 0≤β) :
    E≤(1+(2+β)*K)*(E'+tail+gaussian+arithmetic) := by
  nlinarith only [debit,split,pass,own,price,child,errors,
    mul_nonneg Kz child,mul_nonneg (mul_nonneg βz Kz) errors]

end CommonFieldStep
#print axioms CommonFieldStep.bandDebit
#print axioms CommonFieldStep.integrate
#print axioms CommonFieldStep.combine
