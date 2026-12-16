module

public import ProbePrimeSlots
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! Astra 6.2. Absolute convergence of the real Dedekind series in the
half-plane of convergence, using the actual prime-ideal norm codes. -/
noncomputable section
namespace BitGenusIdealZeta
open scoped NumberField BigOperators

private theorem tuple_sum {s : ℝ} (hs : 1 < s) (d : ℕ) :
    Summable (fun x : Fin d → ℕ => ∏ i, (x i : ℝ) ^ (-s)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have single : Summable (fun k : ℕ => (k : ℝ) ^ (-s)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have both := single.mul_of_nonneg ih
      (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _)
      (fun x => Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg (x i)) _))
    let split (x : Fin (n+1) → ℕ) : ℕ × (Fin n → ℕ) := (x 0, fun i => x i.succ)
    have inj : Function.Injective split := by
      intro x y h
      funext i
      refine Fin.cases (congrArg Prod.fst h) (fun j => ?_) i
      exact congrFun (congrArg Prod.snd h) j
    simpa only [Function.comp_def, split, Fin.prod_univ_succ] using both.comp_injective inj

variable (K : Type*) [Field K] [NumberField K]
local notation "Ideals" => {I : Ideal (𝓞 K) // I ≠ ⊥}

theorem summable {s : ℝ} (hs : 1 < s) :
    Summable (fun I : Ideals => (Ideal.absNorm I.val : ℝ) ^ (-s)) := by
  let D := ProbePrimeSlots.actualSlots (K := K)
  let code (I : Ideals) := D.code I.val
  have inj : Function.Injective code :=
    fun I J h => Subtype.ext (D.code_injective I.property J.property h)
  have sum := (tuple_sum hs (Module.finrank ℚ K)).comp_injective inj
  apply sum.congr
  intro I
  change (∏ i, (D.code I.val i : ℝ)^(-s)) = (Ideal.absNorm I.val : ℝ)^(-s)
  rw [Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg (D.code I.val i)) (-s),
    ← Nat.cast_prod, D.code_total I.val I.property]

def value (s : ℝ) := ∑' I : Ideals, (Ideal.absNorm I.val : ℝ)^(-s)

theorem antitone : AntitoneOn (value K) (Set.Ioi 1) := by
  intro s hs t ht st
  apply Summable.tsum_le_tsum _ (summable K ht) (summable K hs)
  intro I
  have hn : 0 < Ideal.absNorm I.val :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ Ideal.absNorm I.val)
    (neg_le_neg st)

end BitGenusIdealZeta
set_option linter.hashCommand false in
#print axioms BitGenusIdealZeta.summable
set_option linter.hashCommand false in
#print axioms BitGenusIdealZeta.antitone
