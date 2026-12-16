module

public import GaussianCells
public import FibreReindex

@[expose] public section

/-! Astra 6.2. Assembly of signed finite arithmetic cells using their genuine
Gaussian masses on a countable lattice, with explicit omitted mass. -/
noncomputable section
namespace GaussianCellAssembly
open Finset FibreWeights GaussianCells FiniteExpectation
open scoped Classical BigOperators

theorem boundedMean {α : Type*} (w f : α→ℝ) (sw : Summable w) (wz : ∀i,0≤w i)
    (wp : 0<∑'i,w i) (hf : ∀i,|f i|≤1) : mean w (fun i => |f i|)≤1 := by
  unfold mean
  apply (div_le_one wp).mpr
  exact (CoefficientLaw.boundedMul sw wz _ (fun i => by simpa only [abs_abs] using hf i)).tsum_le_tsum
    (fun i => mul_le_of_le_one_right (wz i) (hf i)) sw

theorem collect {α ι : Type*} [DecidableEq α] (I : Finset ι) (c : ι→Finset α)
    (dis : (I:Set ι).PairwiseDisjoint c) (w f : α→ℝ) (sw : Summable w) (wz : ∀i,0≤w i)
    (wp : 0<∑'i,w i) (hf : ∀i,|f i|≤1) {ε δ : ℝ} (ez : 0≤ε)
    (each : ∀j∈I,|∑i∈c j,w i*f i|≤ε*(∑i∈c j,w i))
    (omittedMass : (∑'i : {i // i∉I.biUnion c}, w i.val)≤δ*(∑'i,w i)) :
    |mean w f|≤ε+δ := by
  let S := I.biUnion c
  have sf := CoefficientLaw.boundedMul sw wz f hf
  have total := sf.sum_add_tsum_subtype_compl S
  have central : |∑i∈S,w i*f i|≤ε*(∑i∈S,w i) := by
    simp only [S,sum_biUnion dis]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans_eq (mul_sum _ _ _).symm)
  have out : |∑'i : {i // i∉S},w i.val*f i.val|≤∑'i : {i // i∉S}, w i.val := by
    let s := sf.subtype (· ∉ S)
    rw [←Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm s.norm).trans
    apply s.norm.tsum_le_tsum _ (sw.subtype (· ∉ S))
    intro i;change ‖w i.val*f i.val‖≤w i.val;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wz _)]
    exact mul_le_of_le_one_right (wz _) (hf _)
  unfold mean
  rw [abs_div,abs_of_pos wp,div_le_iff₀ wp,←total]
  have half := mul_le_mul_of_nonneg_left (sw.sum_le_tsum S (fun i _ => wz i)) ez
  exact (abs_add_le _ _).trans ((add_le_add (central.trans half) (out.trans omittedMass)).trans_eq (add_mul _ _ _).symm)

theorem localToSum (S : Finset Point) (ne : S.Nonempty) (w f : Point→ℝ) (wp : ∀i∈S,0<w i) (E : ℝ)
    (h : |(equalWeight S ne).mean (fun i => w i*f i)/(equalWeight S ne).mean w|≤E) :
    |∑i∈S,w i*f i|≤E*∑i∈S,w i := by
  have cs : (0:ℝ)<S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have s : 0<∑i∈S,w i := sum_pos wp ne
  have ratio (x y : ℝ) : x/(S.card:ℝ)/(y/(S.card:ℝ))=x/y := by
    rw [div_div_eq_mul_div,div_mul_eq_mul_div];field_simp [cs.ne']
  rw [show (equalWeight S ne).mean (fun i => w i*f i)=_ from Law.uniform_tape S ne _,
      show (equalWeight S ne).mean w=_ from Law.uniform_tape S ne _,
      ratio,abs_div,abs_of_pos s] at h
  exact (div_le_iff₀ s).mp h

end GaussianCellAssembly
#print axioms GaussianCellAssembly.collect
#print axioms GaussianCellAssembly.localToSum
