module

public import BitCMDistribution
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Pairing opposite cosets gives one quadratic denominator per pair. -/
noncomputable section
namespace BitCMRational
open scoped PeriodPair Topology
open Polynomial Filter

private theorem distinct {p : ℕ} [NeZero p] (hp : p.Prime) (h : 2 < p)
    (i : Fin p) (hi : i ≠ 0) : -i ≠ i := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  intro e
  have hi' : i.val ≠ 0 := fun eq => hi (Fin.ext eq)
  have he := congrArg Fin.val e
  rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)] at he
  omega

private theorem combine {p : ℕ} [NeZero p] (hp : p.Prime) (h : 2 < p)
    (f : Fin p → ℂ → ℂ) (x : ℂ → ℂ) (zero : ∀ z, f 0 z = x z)
    (pair : ∀ i : Fin p, i ≠ 0 → ∃ A B : Polynomial ℂ,
      B ≠ 0 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (f i z + f (-i) z) * B.eval (x z) = A.eval (x z))
    (S : Finset (Fin p)) (mem : 0 ∈ S) (sym : ∀ i ∈ S, -i ∈ S) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ P.natDegree ≤ S.card ∧ Q.natDegree < S.card ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (∑ i ∈ S, f i z) * Q.eval (x z) = P.eval (x z) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ex : ∃ i ∈ S, i ≠ 0
    · obtain ⟨i,hi,hn⟩ := ex
      have ne := distinct hp h i hn
      have hm : -i ∈ S.erase i := Finset.mem_erase.mpr ⟨ne,sym i hi⟩
      let T := (S.erase i).erase (-i)
      have small : T ⊂ S := (Finset.erase_ssubset hm).trans (Finset.erase_ssubset hi)
      have count : S.card = T.card + 2 := by
        have a := Finset.card_erase_add_one hi
        have b := Finset.card_erase_add_one hm
        unfold T
        omega
      have mem' : 0 ∈ T := Finset.mem_erase.mpr ⟨(neg_ne_zero.mpr hn).symm,
        Finset.mem_erase.mpr ⟨hn.symm,mem⟩⟩
      have sym' : ∀ j ∈ T, -j ∈ T := by
        intro j hj
        obtain ⟨n₁,n₂,hj⟩ := (show j ≠ -i ∧ j ≠ i ∧ j ∈ S by
          simpa only [T, Finset.mem_erase] using hj)
        exact Finset.mem_erase.mpr ⟨fun e => n₂ (neg_injective e),
          Finset.mem_erase.mpr ⟨fun e => n₁ (by rw [← e,neg_neg]),sym j hj⟩⟩
      obtain ⟨P,Q,q,dP,dQ,ev⟩ := ih T small mem' sym'
      obtain ⟨A,B,b,dA,dB,ab⟩ := pair i hn
      refine ⟨P*B + A*Q,Q*B,mul_ne_zero q b,?_,?_,?_⟩
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_mul_le.trans (by omega)
        · exact natDegree_mul_le.trans (by omega)
      · exact lt_of_le_of_lt natDegree_mul_le (by omega)
      · filter_upwards [ev,ab] with z hz hab
        have sum : (∑ j ∈ S, f j z) = (∑ j ∈ T, f j z) + (f i z + f (-i) z) := by
          rw [← Finset.sum_erase_add _ _ hi,← Finset.sum_erase_add _ _ hm]
          unfold T
          abel
        rw [sum,eval_add,eval_mul,eval_mul,eval_mul,← hz,← hab]
        ring
    · have eq : S = {0} := by
        ext j
        rw [Finset.mem_singleton]
        exact ⟨fun hj => by_contra fun hn => ex ⟨j,hj,hn⟩,fun e => e.symm ▸ mem⟩
      subst S
      refine ⟨X,1,one_ne_zero,by simp,by simp,Eventually.of_forall fun z => ?_⟩
      simp [zero]

private theorem paired_values {p : ℕ} [NeZero p] (L : PeriodPair) (u : Fin p → ℂ)
    (sym : ∀ i, u (-i) = -u i ∨ u (-i) + u i ∈ L.lattice) (i : Fin p) :
    ℘[L] (u (-i)) = ℘[L] (u i) ∧ ℘'[L] (u (-i)) = -℘'[L] (u i) := by
  have mem : u (-i) + u i ∈ L.lattice := by
    rcases sym i with eq | mem
    · rw [eq,neg_add_cancel]
      exact L.lattice.zero_mem
    · exact mem
  let l : L.lattice := ⟨_,mem⟩
  have e : u (-i) = -u i + (l : ℂ) := by
    change u (-i) = -u i + (u (-i) + u i)
    abel
  rw [e,L.weierstrassP_add_coe,L.derivWeierstrassP_add_coe,L.weierstrassP_neg,L.derivWeierstrassP_neg]
  exact ⟨rfl,rfl⟩

private theorem avoid (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), z + w ∉ L.lattice := by
  have f : ContinuousAt (fun z : ℂ => z + w) 0 := continuousAt_id.add_const _
  exact (f.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (L.isClosed_lattice.isOpen_compl.eventually_mem (by simpa using hw))

set_option maxHeartbeats 1200000 in
theorem rational {p : ℕ} [NeZero p] (hp : p.Prime) (h : 2 < p)
    (L : PeriodPair) (α : ℂ) (ha : α ≠ 0) (u : Fin p → ℂ) (hu : u 0 = 0)
    (sym : ∀ i, u (-i) = -u i ∨ u (-i) + u i ∈ L.lattice)
    (off : ∀ i, i ≠ 0 → u i ∉ L.lattice)
    (e : (Fin p × L.lattice) ≃ L.lattice)
    (he : ∀ i l, (e (i,l) : ℂ) = α * (l.val - u i))
    (add : ∀ z w : ℂ, z ∉ L.lattice → w ∉ L.lattice → z+w ∉ L.lattice →
      4 * (℘[L] z - ℘[L] w)^2 * ℘[L] (z+w) =
        4 * ℘[L] z * ℘[L] w * (℘[L] z + ℘[L] w) - L.g₂ * (℘[L] z + ℘[L] w) -
          2 * L.g₃ - 2 * ℘'[L] z * ℘'[L] w) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ P.natDegree ≤ p ∧ Q.natDegree < p ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), ℘[L] (α*z) * Q.eval (℘[L] z) = P.eval (℘[L] z) := by
  let f := fun (i : Fin p) (z : ℂ) => ℘[L] (z+u i) - ℘[L] (u i)
  have zero (z : ℂ) : f 0 z = ℘[L] z := by simp [f,hu]
  have punctured : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hn
    exact fun hit => hz ⟨hit,hn⟩
  have pair (i : Fin p) (hi : i ≠ 0) : ∃ A B : Polynomial ℂ,
      B ≠ 0 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (f i z + f (-i) z) * B.eval (℘[L] z) = A.eval (℘[L] z) := by
    let a := ℘[L] (u i)
    refine ⟨C (6*a^2 - L.g₂/2)*X + C (-(2*a^3 + L.g₂*a/2 + L.g₃)),
      (X - C a)^2,pow_ne_zero _ (X_sub_C_ne_zero a),?_,?_,?_⟩
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; decide)
      · rw [natDegree_C]; decide
    · exact natDegree_pow_le.trans (by simp)
    · have h₁ := off i hi
      have h₂ := off (-i) (neg_ne_zero.mpr hi)
      filter_upwards [punctured,avoid L h₁,avoid L h₂] with z hz hz₁ hz₂
      have e₁ := add z (u i) hz h₁ hz₁
      have e₂ := add z (u (-i)) hz h₂ hz₂
      obtain ⟨xe,ye⟩ := paired_values L u sym i
      rw [xe,ye] at e₂
      simp only [f,eval_pow,eval_sub,eval_X,eval_C,eval_add,eval_mul,xe,a]
      linear_combination (1/4 : ℂ)*e₁ + (1/4 : ℂ)*e₂
  obtain ⟨P,Q,q,dP,dQ,ev⟩ := combine hp h f (℘[L]) zero pair Finset.univ
    (Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ,Fintype.card_fin] at dP dQ
  refine ⟨P,C (α^2)*Q,mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ ha)) q,dP,?_,?_⟩
  · exact lt_of_le_of_lt natDegree_mul_le (by simpa using dQ)
  · filter_upwards [ev] with z hz
    rw [eval_mul,eval_C,← mul_assoc,mul_comm _ (α^2),BitCMDistribution.dist L α ha u e he]
    exact hz

end BitCMRational
#print axioms BitCMRational.rational
