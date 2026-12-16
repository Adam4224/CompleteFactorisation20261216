module

public import RationalPopulationResidual
public import SmoothDenominatorMarginal

@[expose] public section

/-! Astra 6.2. Original-law two-sided large-sieve control for the
physical point population about the uniform principal term. Only an
explicit Dirichlet-GRH interval error is subtracted in each cell. -/
noncomputable section
namespace OriginalSmoothRationalGrid
open Finset Real RationalPointInverse PhysicalRationalHistogram SmoothDenominatorMarginal
open RationalSampling RationalGridEnergy RationalPopulationResidual
open scoped Classical BigOperators
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def reference (Q q : ℕ) (V B : Finset ℕ) :=
  ((V.card:ℝ)*B.card/q.totient)/(Q.totient:ℝ)

def allowance (C : ℝ) (Q q t len : ℕ) (B : Finset ℕ) :=
  (2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*(t:ℝ)^(1/2+SmoothPrefixTransfer.loss))*
    sqrt ((B.card:ℝ)*(1+(len:ℝ)/q))/(Q.totient:ℝ)

def excess (C : ℝ) (q Q e cap t len : ℕ) (a : ℕ×ZMod q) (V B : Finset ℕ) :=
  max (|((raw q Q a.1 e cap a.2 V B).card:ℝ)-reference Q q V B|-allowance C Q q t len B) 0

theorem integrated (grh : CharacterAbel.GRH) : ∃C : ℝ, 0≤C ∧
    ∀(q e M lo T cap y : ℕ) [NeZero q] (qs rs V B : Finset ℕ)
    (vb : Finset I) (bb : Finset J) (vkey : ℕ→I) (bkey : ℕ→J)
    (vLo vHi : I→ℕ) (bLo bLen : J→ℕ)
    (wQ : ∀Q : ℕ,(ZMod Q)ˣ) (wq Qu : ℕ→(ZMod q)ˣ)
    (allowed : ℕ→Finset (ℕ×ZMod q)) (u : ∀Q : ℕ,(ℕ×ZMod q)→(ZMod Q)ˣ×(ZMod q)ˣ),
    0<M → 0<e → (∀v∈V,vkey v∈vb) → (∀b∈B,bkey b∈bb) →
    (∀i∈vb,vLo i≤vHi i ∧ cell V vkey i=numerators q y (vLo i) (vHi i)) →
    (∀j∈bb,cell B bkey j⊆Ico (bLo j) (bLo j+bLen j)) →
    (∀Q∈qs,Q.Prime ∧ lo≤Q ∧ Q≤M ∧ Q.Coprime q) → (∀Q∈qs,∀r∈rs,r<Q) →
    (∀v∈V,∀b∈B,v*b≤T) → (∀v∈V,0<v) → (∀b∈B,b.Prime ∧ b≤cap) →
    (∀Q∈qs,∀v∈V,v.Coprime Q ∧ v.Coprime q) → (∀Q∈qs,∀b∈B,b.Coprime Q ∧ b.Coprime q) →
    (∀Q∈qs,((Qu Q):ZMod q)=Q) → (∀Q∈qs,((wQ Q):ZMod Q)*e=1) → (∀Q∈qs,((wq Q):ZMod q)*e=1) →
    (∀Q∈qs,allowed Q⊆rs ×ˢ univ) → (∀Q∈qs,∀t∈allowed Q,code Q q (wQ Q) (wq Q) t=embed Q q (u Q t)) →
    (∀Q∈qs,∀t∈allowed Q,∀v∈V,∀b∈B,e*v≤t.1*b) →
    (lo:ℝ)*(∑i∈vb,∑j∈bb,∑Q∈qs,∑a∈allowed Q,(excess C q Q e cap (vHi i) (bLen j) a (cell V vkey i) (cell B bkey j))^2)≤
      ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*(V.card:ℝ)*B.card) := by
  obtain ⟨C,cz,base⟩ := fromGRH grh
  refine ⟨C,cz,?_⟩
  intro q e M lo T cap y instanceQ qs rs V B vb bb vkey bkey vLo vHi bLo bLen wQ wq Qu allowed u
    mp ep vBins bBins vCells bCells pr short height pos den vc bc qu iq il sub ue geo
  have all := sampled q M lo T mp qs rs V B vb bb vkey bkey vBins bBins (fun Q h => (pr Q h).1)
    (fun Q h => ⟨(pr Q h).2.1,(pr Q h).2.2.1⟩) short height pos (fun b h => (den b h).1) vc bc wQ wq Qu qu
  apply le_trans _ all
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg lo)
  apply sum_le_sum;intro i hi
  apply sum_le_sum;intro j hj
  apply sum_le_sum;intro Q hQ
  letI : NeZero Q := ⟨(pr Q hQ).1.ne_zero⟩
  let V' := cell V vkey i;let B' := cell B bkey j
  let cost := sampleCost Q q V' B' (wQ Q) (wq Q)
  have ez (a) : 0≤cost a := sum_nonneg (fun _ _ => by split <;> first | exact sq_nonneg _ | exact le_rfl)
  rw [sampleSum,dif_neg (pr Q hQ).1.ne_zero]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sub Q hQ) (fun a _ _ => ez a))
  apply sum_le_sum;intro a ha
  have signed := signedCount q Q a.1 e cap a.2 V' B' (wQ Q) (wq Q) (u Q a) ep (pr Q hQ).2.2.2
    (fun b hb => (den b (mem_filter.mp hb).1).2)
    (fun v hv b hb => geo Q hQ a ha v (mem_filter.mp hv).1 b (mem_filter.mp hb).1)
    (iq Q hQ) (il Q hQ) (fun v hv => vc Q hQ v (mem_filter.mp hv).1)
    (fun b hb => bc Q hQ b (mem_filter.mp hb).1) (ue Q hQ a ha)
  have principal := base Q q y (vLo i) (vHi i) (bLo j) (bLen j) B' (u Q a) (vCells i hi).1
    (bCells j hj) (fun b hb => (bc Q hQ b (mem_filter.mp hb).1).2)
  rw [←(vCells i hi).2,ZMod.card_units_eq_totient] at principal
  let n : ℝ := (raw q Q a.1 e cap a.2 V' B').card
  let m := marginal Q q V' B' (u Q a);let c := reference Q q V' B'
  let z := allowance C Q q (vHi i) (bLen j) B'
  change |m-c|≤z at principal
  change (n-m)^2=cost a at signed
  have tri : |n-c|≤|n-m|+|m-c| := by rw [show n-c=(n-m)+(m-c) by ring];exact abs_add_le _ _
  have le : max (|n-c|-z) 0≤|n-m| := max_le (by linarith only [tri,principal]) (abs_nonneg _)
  change (max (|n-c|-z) 0)^2≤cost a
  exact (pow_le_pow_left₀ (le_max_right _ _) le 2).trans_eq ((sq_abs _).trans signed)

end OriginalSmoothRationalGrid
#print axioms OriginalSmoothRationalGrid.integrated
