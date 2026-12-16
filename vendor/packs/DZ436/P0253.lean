-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.Topology.LocallyConstant.Basic
public import DZ436.P0053
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.RepresentationTheory.Character
public import DZ436.P0239
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DZ436.P0249
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Cubic.NormalizedInductionWeights
section






namespace DedekindZetaZeroFree.KPLocalPrincipalSeriesNormWeights

theorem exp_mul_log_real {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Complex.exp ((a : ℂ) * (Real.log r : ℂ)) = (r ^ a : ℝ) := by
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos hr, mul_comm]

theorem absolute_pow {U : Type*} [Monoid U] (R : U → ℝ)
    (h1 : R 1 = 1) (hm : ∀ x y, R (x * y) = R x * R y)
    (y : U) (n : ℕ) : R (y ^ n) = R y ^ n := by
  induction n with
  | zero => simp [h1]
  | succ n hn => simp [pow_succ, hm, hn]

theorem cube_weights {q : ℝ} (hq : 0 < q) :
    Complex.exp (((1 / 6 : ℝ) : ℂ) * (Real.log ((q ^ (-1 : ℝ)) ^ (3 : ℕ)) : ℂ)) =
      (q ^ (-1 / 2 : ℝ) : ℝ) ∧
    Complex.exp (((1 / 2 : ℝ) : ℂ) * (Real.log ((q ^ (-1 : ℝ)) ^ (3 : ℕ)) : ℂ)) =
      (q ^ (-3 / 2 : ℝ) : ℝ) ∧
    Complex.exp (((1 / 6 : ℝ) : ℂ) * (Real.log (((q ^ (-1 : ℝ))⁻¹) ^ (3 : ℕ)) : ℂ)) =
      (q ^ (1 / 2 : ℝ) : ℝ) := by
  have hr : 0 < q ^ (-1 : ℝ) := Real.rpow_pos_of_pos hq _
  constructor
  · rw [exp_mul_log_real (pow_pos hr _) _, ← Real.rpow_natCast,
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    norm_num
  constructor
  · rw [exp_mul_log_real (pow_pos hr _) _, ← Real.rpow_natCast,
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    norm_num
  · rw [exp_mul_log_real (pow_pos (inv_pos.mpr hr) _) _, ← Real.rpow_neg_one,
      ← Real.rpow_mul hq.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    norm_num

end DedekindZetaZeroFree.KPLocalPrincipalSeriesNormWeights

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.LocalCoinvariantExactness
section









section

namespace DedekindZetaZeroFree.KPCoinvariants.TransversalAverages

open ValuativeRel

private lemma compact_bound {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (S : Set K) (hS : IsCompact S) :
    ∃ γ : (ValueGroupWithZero K)ˣ, S ⊆ {x | valuation K x ≤ γ} := by
  let v := valuation K
  have hopen (γ : (ValueGroupWithZero K)ˣ) : IsOpen {x | v x ≤ γ} := by
    obtain ⟨z, hz⟩ := valuation_surjective (γ : ValueGroupWithZero K)
    have hz0 : z ≠ 0 := by
      intro h
      exact γ.ne_zero (by simpa [h] using hz.symm)
    have ho := Valuation.isOpen_closedBall (v := v) (r := v.restrict z)
      (by simpa using hz0)
    convert ho using 1
    ext x
    change v x ≤ (γ : ValueGroupWithZero K) ↔ v.restrict x ≤ v.restrict z
    rw [Valuation.restrict_le_iff, hz]
  apply hS.elim_directed_cover (fun γ : (ValueGroupWithZero K)ˣ => {x | v x ≤ γ}) hopen
  · intro x _
    apply Set.mem_iUnion.mpr
    refine ⟨Units.mk0 (max (v x) 1)
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))), ?_⟩
    exact le_max_left (v x) 1
  · intro a b
    refine ⟨if a ≤ b then b else a, ?_, ?_⟩
    · intro x hx
      split_ifs with h
      · exact le_trans (show v x ≤ a from hx) (show (a : ValueGroupWithZero K) ≤ b from h)
      · exact hx
    · intro x hx
      split_ifs with h
      · exact hx
      · exact le_trans (show v x ≤ b from hx)
          (show (b : ValueGroupWithZero K) ≤ a from le_of_not_ge h)

private lemma finite_transversal {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (J L : AddSubgroup K) (hJo : IsOpen (J : Set K)) (hLc : IsCompact (L : Set K)) :
    ∃ R : Finset K, (∀ r ∈ R, r ∈ L) ∧
      (∀ l ∈ L, ∃! r : {r // r ∈ R}, l - r.val ∈ J) ∧ R.Nonempty := by
  classical
  let mk : K → K ⧸ J := QuotientAddGroup.mk
  let Q : Set (K ⧸ J) := mk '' (L : Set K)
  letI : DiscreteTopology (K ⧸ J) := QuotientAddGroup.discreteTopology hJo
  have hQ : Q.Finite := (hLc.image QuotientAddGroup.continuous_mk).finite_of_discrete
  letI : Finite Q := hQ.to_subtype
  have hex (q : Q) : ∃ r : K, r ∈ L ∧ mk r = q.val := q.property
  let rep (q : Q) : K := Classical.choose (hex q)
  have hrep (q : Q) : rep q ∈ L ∧ mk (rep q) = q.val := Classical.choose_spec (hex q)
  have hR : (Set.range rep).Finite := Set.finite_range rep
  let R := hR.toFinset
  have hmem (r : K) : r ∈ R ↔ ∃ q : Q, rep q = r := by simp [R]
  refine ⟨R, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, rfl⟩ := (hmem r).mp hr
    exact (hrep q).1
  · intro l hl
    let q : Q := ⟨mk l, ⟨l, hl, rfl⟩⟩
    have hr : rep q ∈ R := (hmem _).mpr ⟨q, rfl⟩
    refine ⟨⟨rep q, hr⟩, ?_, ?_⟩
    · apply QuotientAddGroup.eq_iff_sub_mem.mp
      exact (hrep q).2.symm
    · intro r hr'
      obtain ⟨q', hq'⟩ := (hmem r.val).mp r.property
      have heq : q' = q := by
        apply Subtype.ext
        change q'.val = mk l
        rw [← (hrep q').2, hq']
        exact (QuotientAddGroup.eq_iff_sub_mem.mpr hr').symm
      apply Subtype.ext
      change r.val = rep q
      rw [← hq', heq]
  · let q : Q := ⟨mk 0, ⟨0, L.zero_mem, rfl⟩⟩
    exact ⟨rep q, (hmem _).mpr ⟨q, rfl⟩⟩

theorem compactOpen_enlargement_transversal
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (J : AddSubgroup K) (hJo : IsOpen (J : Set K))
    (hJc : IsCompact (J : Set K)) (F : Finset K) :
    ∃ L : AddSubgroup K, ∃ R : Finset K,
      IsOpen (L : Set K) ∧ IsCompact (L : Set K) ∧ J ≤ L ∧
      (∀ n ∈ F, n ∈ L) ∧
      ((∀ r ∈ R, r ∈ L) ∧
        ∀ l ∈ L, ∃! r : {r // r ∈ R}, l - r.val ∈ J) ∧
      R.Nonempty := by
  classical
  obtain ⟨γ, hγ⟩ := compact_bound ((J : Set K) ∪ (F : Set K))
    (hJc.union F.finite_toSet.isCompact)
  let L := (valuation K).leAddSubgroup (γ : ValueGroupWithZero K)
  have hJL : J ≤ L := fun x hx => hγ (Or.inl hx)
  have hLF : ∀ n ∈ F, n ∈ L := fun n hn => hγ (Or.inr hn)
  have hLo : IsOpen (L : Set K) := AddSubgroup.isOpen_mono hJL hJo
  have hLc : IsCompact (L : Set K) :=
    IsNonarchimedeanLocalField.isCompact_closedBall K γ
  obtain ⟨R, hRL, huniq, hRne⟩ := finite_transversal J L hJo hLc
  exact ⟨L, R, hLo, hLc, hJL, hLF, ⟨hRL, huniq⟩, hRne⟩

end DedekindZetaZeroFree.KPCoinvariants.TransversalAverages

end

section

namespace DedekindZetaZeroFree.KPCoinvariants.TransversalAverages

theorem transversal_average_kills_relation
    {A V : Type*} [AddCommGroup A] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative A) V)
    (ψ : Multiplicative A →* ℂˣ) (J L : AddSubgroup A)
    (hJL : J ≤ L) (R : Finset A)
    (hR : (∀ r ∈ R, r ∈ L) ∧
      ∀ l ∈ L, ∃! r : {r // r ∈ R}, l - r.val ∈ J)
    (hψJ : ∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1)
    (n : A) (hn : n ∈ L) (v : V)
    (hv : ∀ j ∈ J, ρ (Multiplicative.ofAdd j) v = v) :
    ((R.card : ℂ)⁻¹ • ∑ r ∈ R,
      ((ψ (Multiplicative.ofAdd r) : ℂ)⁻¹ • ρ (Multiplicative.ofAdd r)))
      (ρ (Multiplicative.ofAdd n) v - (ψ (Multiplicative.ofAdd n) : ℂ) • v) = 0 := by
  classical
  let T := {r // r ∈ R}
  have hex (r : T) : ∃! s : T, r.val + n - s.val ∈ J :=
    hR.2 (r.val + n) (L.add_mem (hR.1 r.val r.property) hn)
  let p : T → T := fun r => Classical.choose (hex r).exists
  have hp (r : T) : r.val + n - (p r).val ∈ J :=
    Classical.choose_spec (hex r).exists
  have hpinj : Function.Injective p := by
    intro a b hab
    have hd : a.val - b.val ∈ J := by
      have hd' := J.sub_mem (hp a) (hp b)
      rw [hab] at hd'
      convert hd' using 1 <;> abel
    exact (hR.2 a.val (hR.1 a.val a.property)).unique
      (by simp) hd
  have hpbij : Function.Bijective p :=
    ⟨hpinj, Finite.surjective_of_injective hpinj⟩
  have hrepr (a b : A) (hab : a - b ∈ J) :
      ρ (Multiplicative.ofAdd a) v = ρ (Multiplicative.ofAdd b) v := by
    have heq : a = b + (a - b) := by abel
    rw [heq, ofAdd_add, map_mul, Module.End.mul_apply,
      hv (a - b) hab]
  have hchar (a b : A) (hab : a - b ∈ J) :
      ψ (Multiplicative.ofAdd a) = ψ (Multiplicative.ofAdd b) := by
    have heq : a = b + (a - b) := by abel
    rw [heq, ofAdd_add, map_mul, hψJ (a - b) hab, mul_one]
  have hsum :
      (∑ r ∈ R, (ψ (Multiplicative.ofAdd r) : ℂ)⁻¹ •
        ρ (Multiplicative.ofAdd r) (ρ (Multiplicative.ofAdd n) v)) =
      (ψ (Multiplicative.ofAdd n) : ℂ) •
        ∑ r ∈ R, (ψ (Multiplicative.ofAdd r) : ℂ)⁻¹ •
          ρ (Multiplicative.ofAdd r) v := by
    rw [Finset.smul_sum]
    rw [← Finset.sum_coe_sort R (fun r =>
      (ψ (Multiplicative.ofAdd r) : ℂ)⁻¹ •
        ρ (Multiplicative.ofAdd r) (ρ (Multiplicative.ofAdd n) v)),
      ← Finset.sum_coe_sort R (fun r =>
        (ψ (Multiplicative.ofAdd n) : ℂ) •
          ((ψ (Multiplicative.ofAdd r) : ℂ)⁻¹ • ρ (Multiplicative.ofAdd r) v))]
    apply Fintype.sum_bijective p hpbij
    intro r
    have hc : (ψ (Multiplicative.ofAdd (p r).val) : ℂ) =
        (ψ (Multiplicative.ofAdd r.val) : ℂ) * (ψ (Multiplicative.ofAdd n) : ℂ) := by
      rw [← hchar (r.val + n) (p r).val (hp r), ofAdd_add,
        map_mul, Units.val_mul]
    rw [← Module.End.mul_apply, ← map_mul, ← ofAdd_add,
      hrepr (r.val + n) (p r).val (hp r), hc, smul_smul]
    simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_sub, map_smul,
    smul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  simp [smul_smul, mul_comm, mul_left_comm, mul_assoc, Finset.smul_sum]

end DedekindZetaZeroFree.KPCoinvariants.TransversalAverages

end

section

namespace DedekindZetaZeroFree.KPCoinvariants.TransversalAverages

theorem coinvariants_map_injective_of_annihilating_averages
    {A U V : Type*} [AddCommGroup A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative A) U)
    (τ : Representation ℂ (Multiplicative A) V)
    (i : Representation.IntertwiningMap ρ τ) (hi : Function.Injective i)
    (hkill : ∀ v : V, v ∈ Representation.Coinvariants.ker τ →
      ∃ R : Finset A, R.Nonempty ∧
        ((R.card : ℂ)⁻¹ • ∑ n ∈ R, τ (Multiplicative.ofAdd n)) v = 0) :
    Function.Injective (Representation.Coinvariants.map ρ τ i) := by
  classical
  intro x y hxy
  obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective ρ x
  obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective ρ y
  have hrel : i (u - v) ∈ Representation.Coinvariants.ker τ := by
    apply (Representation.Coinvariants.mk_eq_zero τ).mp
    simpa only [map_sub, Representation.Coinvariants.map_mk, sub_eq_zero] using hxy
  obtain ⟨R, hR, hkillR⟩ := hkill (i (u - v)) hrel
  have hcard : (R.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hR)
  have havg : ((R.card : ℂ)⁻¹ • ∑ n ∈ R, ρ (Multiplicative.ofAdd n)) (u - v) = 0 := by
    apply hi
    simpa only [map_zero, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, i.isIntertwining] using hkillR
  have hclass :
      Representation.Coinvariants.mk ρ
        (((R.card : ℂ)⁻¹ • ∑ n ∈ R, ρ (Multiplicative.ofAdd n)) (u - v)) =
      Representation.Coinvariants.mk ρ (u - v) := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      Representation.Coinvariants.mk_self_apply, Finset.sum_const]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  apply (Representation.Coinvariants.mk_eq_iff ρ).mpr
  apply (Representation.Coinvariants.mk_eq_zero ρ).mp
  rw [← hclass, havg, map_zero]

end DedekindZetaZeroFree.KPCoinvariants.TransversalAverages

end

section

namespace DedekindZetaZeroFree.KPCoinvariants
variable {K V W : Type*} [Field K] [TopologicalSpace K] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

def IsSmooth (ρ : Representation ℂ (Multiplicative K) V) : Prop :=
  ∀ v, IsOpen {n : K | ρ (Multiplicative.ofAdd n) v = v}

noncomputable def twistedRepresentation (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) : Representation ℂ (Multiplicative K) V where
  toFun n := (ψ n : ℂ)⁻¹ • ρ n
  map_one' := by simp
  map_mul' n m := by ext v; simp [map_mul, mul_smul]

abbrev Coinvariants (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) :=
  Representation.Coinvariants (twistedRepresentation ρ ψ)

noncomputable def map (ρ : Representation ℂ (Multiplicative K) V)
    (τ : Representation ℂ (Multiplicative K) W) (ψ : Multiplicative K →* ℂˣ)
    (f : Representation.IntertwiningMap ρ τ) : Coinvariants ρ ψ →ₗ[ℂ] Coinvariants τ ψ :=
  Representation.Coinvariants.map _ _
    { toLinearMap := f.toLinearMap
      isIntertwining' n := by ext v; simp [twistedRepresentation, f.isIntertwining] }

noncomputable def psiAverage (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (R : Finset K) : V →ₗ[ℂ] V :=
  (R.card : ℂ)⁻¹ • ∑ n ∈ R, ((ψ (Multiplicative.ofAdd n) : ℂ)⁻¹ • ρ (Multiplicative.ofAdd n))

def IsTransversal (J L : AddSubgroup K) (R : Finset K) : Prop :=
  (∀ r ∈ R, r ∈ L) ∧
  ∀ l ∈ L, ∃! r : {r // r ∈ R}, l - r.val ∈ J

variable {K U V W : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem commonLevel (ρ : Representation ℂ (Multiplicative K) V)
    (hρ : IsSmooth ρ) (ψ : Multiplicative K →* ℂˣ)
    (hψc : Continuous ψ) (hψs : IsLocallyConstant ψ)
    (T : Finset V) :
    ∃ J : AddSubgroup K, IsOpen (J : Set K) ∧ IsCompact (J : Set K) ∧
      (∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1) ∧
      (∀ v ∈ T, ∀ j ∈ J, ρ (Multiplicative.ofAdd j) v = v) := by
  classical
  let O : Set K := {j | ψ (Multiplicative.ofAdd j) = 1} ∩
    ⋂ v ∈ T, {j | ρ (Multiplicative.ofAdd j) v = v}
  have hO : IsOpen O :=
    ((hψs.isOpen_fiber 1).preimage continuous_ofAdd).inter
      (isOpen_biInter_finset fun v _ => hρ v)
  have h0 : (0 : K) ∈ O := by simp [O]
  obtain ⟨γ, _, hγ⟩ :=
    (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp (hO.mem_nhds h0)
  obtain ⟨t, ht0, ht⟩ := Valuation.IsNontrivial.exists_lt_one
    (v := ValuativeRel.valuation K)
  let β := (γ : ValuativeRel.ValueGroupWithZero K) * ValuativeRel.valuation K t
  have hβ0 : β ≠ 0 := mul_ne_zero (Units.ne_zero γ) (by simpa using ht0)
  have hβγ : β < (γ : ValuativeRel.ValueGroupWithZero K) := by
    simpa [β] using mul_lt_mul_of_pos_left ht (pos_iff_ne_zero.mpr (Units.ne_zero γ))
  let J := (ValuativeRel.valuation K).leAddSubgroup β
  have hJO : (J : Set K) ⊆ O := fun j hj => hγ (hj.trans_lt hβγ)
  have hJopen : IsOpen (J : Set K) := by
    obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective β
    change IsOpen {x | ValuativeRel.valuation K x ≤ β}
    rw [← ha]
    simp_rw [← (ValuativeRel.valuation K).restrict_le_iff]
    apply Valuation.isOpen_closedBall
    simpa [← ha] using hβ0
  refine ⟨J, hJopen, IsNonarchimedeanLocalField.isCompact_closedBall K β, ?_, ?_⟩
  · intro j hj
    exact (hJO hj).1
  · intro v hv j hj
    exact Set.mem_iInter.mp (Set.mem_iInter.mp (hJO hj).2 v) hv

theorem killsFiniteRelations (ρ : Representation ℂ (Multiplicative K) V)
    (hρ : IsSmooth ρ) (ψ : Multiplicative K →* ℂˣ)
    (hψc : Continuous ψ) (hψs : IsLocallyConstant ψ)
    (S : Finset (K × V)) :
    ∃ J L : AddSubgroup K, ∃ R : Finset K,
      IsOpen (J : Set K) ∧ IsCompact (J : Set K) ∧
      IsOpen (L : Set K) ∧ IsCompact (L : Set K) ∧ J ≤ L ∧
      IsTransversal J L R ∧ R.Nonempty ∧
      (∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1) ∧
      (∀ nv ∈ S, nv.1 ∈ L ∧ ∀ j ∈ J, ρ (Multiplicative.ofAdd j) nv.2 = nv.2) ∧
      (∀ nv ∈ S, psiAverage ρ ψ R
        (ρ (Multiplicative.ofAdd nv.1) nv.2 - (ψ (Multiplicative.ofAdd nv.1) : ℂ) • nv.2) = 0) := by
  classical
  obtain ⟨J, hJo, hJc, hψJ, hfix⟩ :=
    commonLevel ρ hρ ψ hψc hψs (S.image Prod.snd)
  obtain ⟨L, R, hLo, hLc, hJL, hcontains, hR, hRne⟩ :=
    TransversalAverages.compactOpen_enlargement_transversal J hJo hJc (S.image Prod.fst)
  refine ⟨J, L, R, hJo, hJc, hLo, hLc, hJL, hR, hRne, hψJ, ?_, ?_⟩
  · intro nv hnv
    exact ⟨hcontains nv.1 (Finset.mem_image.mpr ⟨nv, hnv, rfl⟩),
      hfix nv.2 (Finset.mem_image.mpr ⟨nv, hnv, rfl⟩)⟩
  · intro nv hnv
    exact TransversalAverages.transversal_average_kills_relation ρ ψ J L hJL R hR hψJ
      nv.1 (hcontains nv.1 (Finset.mem_image.mpr ⟨nv, hnv, rfl⟩)) nv.2
      (hfix nv.2 (Finset.mem_image.mpr ⟨nv, hnv, rfl⟩))

theorem killsRelation (ρ : Representation ℂ (Multiplicative K) V)
    (hρ : IsSmooth ρ) (ψ : Multiplicative K →* ℂˣ)
    (hψc : Continuous ψ) (hψs : IsLocallyConstant ψ)
    (v : V) (hv : v ∈ Representation.Coinvariants.ker (twistedRepresentation ρ ψ)) :
    ∃ J L : AddSubgroup K, ∃ R : Finset K,
      IsOpen (J : Set K) ∧ IsCompact (J : Set K) ∧
      IsOpen (L : Set K) ∧ IsCompact (L : Set K) ∧ J ≤ L ∧
      IsTransversal J L R ∧ R.Nonempty ∧
      (∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1) ∧
      (∀ j ∈ J, ρ (Multiplicative.ofAdd j) v = v) ∧
      psiAverage ρ ψ R v = 0 := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  let f : Multiplicative K × V → K × V :=
    fun nv => (Multiplicative.toAdd nv.1, (ψ nv.1 : ℂ)⁻¹ • nv.2)
  obtain ⟨J, L, R, hJo, hJc, hLo, hLc, hJL, hR, hRne, hψJ, hfix, hkill⟩ :=
    killsFiniteRelations ρ hρ ψ hψc hψs (insert (0, v) (c.support.image f))
  refine ⟨J, L, R, hJo, hJc, hLo, hLc, hJL, hR, hRne, hψJ, ?_, ?_⟩
  · exact (hfix (0, v) (Finset.mem_insert_self _ _)).2
  · rw [← hc]
    change psiAverage ρ ψ R
      (∑ nv ∈ c.support, c nv • ((twistedRepresentation ρ ψ) nv.1 nv.2 - nv.2)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro nv hnv
    rw [map_smul]
    have hk := hkill (f nv) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨nv, hnv, rfl⟩))
    have he : ρ (Multiplicative.ofAdd (f nv).1) (f nv).2 -
        (ψ (Multiplicative.ofAdd (f nv).1) : ℂ) • (f nv).2 =
        (twistedRepresentation ρ ψ) nv.1 nv.2 - nv.2 := by
      simp [f, twistedRepresentation, smul_smul, Units.ne_zero]
    rw [he] at hk
    simp [hk]

theorem exact (ρU : Representation ℂ (Multiplicative K) U)
    (ρV : Representation ℂ (Multiplicative K) V)
    (ρW : Representation ℂ (Multiplicative K) W)
    (hU : IsSmooth ρU) (hV : IsSmooth ρV) (hW : IsSmooth ρW)
    (ψ : Multiplicative K →* ℂˣ)
    (hψc : Continuous ψ) (hψs : IsLocallyConstant ψ)
    (i : Representation.IntertwiningMap ρU ρV)
    (p : Representation.IntertwiningMap ρV ρW)
    (hi : Function.Injective i)
    (hp : Function.Surjective p)
    (hex : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) :
    Function.Injective (map ρU ρV ψ i) ∧
      LinearMap.range (map ρU ρV ψ i) = LinearMap.ker (map ρV ρW ψ p) ∧
      Function.Surjective (map ρV ρW ψ p) := by
  refine ⟨?_, ?_, ?_⟩
  · change Function.Injective (Representation.Coinvariants.map
      (twistedRepresentation ρU ψ) (twistedRepresentation ρV ψ) _)
    apply TransversalAverages.coinvariants_map_injective_of_annihilating_averages
      (twistedRepresentation ρU ψ) (twistedRepresentation ρV ψ) _ hi
    intro v hv
    obtain ⟨J, L, R, hJo, hJc, hLo, hLc, hJL, hR, hRne, hψJ, hfix, hkill⟩ :=
      killsRelation ρV hV ψ hψc hψs v hv
    refine ⟨R, hRne, ?_⟩
    change psiAverage ρV ψ R v = 0
    exact hkill
  · apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective
        (twistedRepresentation ρU ψ) u
      change Representation.Coinvariants.mk (twistedRepresentation ρW ψ) (p (i v)) = 0
      have hv : i v ∈ LinearMap.ker p.toLinearMap := by
        rw [← hex]
        exact LinearMap.mem_range_self _ v
      have hz : p (i v) = 0 := hv
      rw [hz, map_zero]
    · have hk : Representation.Coinvariants.ker (twistedRepresentation ρW ψ) ≤
          (Representation.Coinvariants.ker (twistedRepresentation ρV ψ)).map p.toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨n, w⟩, rfl⟩
        obtain ⟨v, rfl⟩ := hp w
        refine ⟨(twistedRepresentation ρV ψ) n v - v,
          Representation.Coinvariants.sub_mem_ker n v, ?_⟩
        simp [twistedRepresentation, p.isIntertwining]
      intro u hu
      obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective
        (twistedRepresentation ρV ψ) u
      have hpv : p v ∈ Representation.Coinvariants.ker (twistedRepresentation ρW ψ) :=
        (Representation.Coinvariants.mk_eq_zero _).mp hu
      obtain ⟨r, hr, hpr⟩ := hk hpv
      change p r = p v at hpr
      have hvr : v - r ∈ LinearMap.range i.toLinearMap := by
        rw [hex]
        change p (v - r) = 0
        simp [hpr]
      obtain ⟨t, ht⟩ := hvr
      refine ⟨Representation.Coinvariants.mk (twistedRepresentation ρU ψ) t, ?_⟩
      change Representation.Coinvariants.mk (twistedRepresentation ρV ψ) (i t) =
        Representation.Coinvariants.mk (twistedRepresentation ρV ψ) v
      apply (Representation.Coinvariants.mk_eq_iff _).mpr
      change i t = v - r at ht
      rw [ht]
      convert (Representation.Coinvariants.ker (twistedRepresentation ρV ψ)).neg_mem hr using 1 <;> abel
  · intro w
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective
      (twistedRepresentation ρW ψ) w
    obtain ⟨u, rfl⟩ := hp v
    exact ⟨Representation.Coinvariants.mk (twistedRepresentation ρV ψ) u, rfl⟩

variable {G : Type*} [Group G]

theorem restrict_smooth {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : Representation ℂ G V)
    (hρ : ∀ v, IsOpen {g : G | ρ g v = v})
    (n : Multiplicative K →* G) (hn : Continuous n) :
    IsSmooth (ρ.comp n) := by
  intro v
  exact (hρ v).preimage (hn.comp continuous_ofAdd)

end DedekindZetaZeroFree.KPCoinvariants

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.NonarchimedeanWhittakerBounds
section









noncomputable section

open Filter
open scoped Topology

namespace DedekindZetaZeroFree.KPFiniteLocal

def ordinaryDifferences {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (n : AddChar K G) : Submodule ℂ V :=
  Submodule.span ℂ {z | ∃ (x : K) (φ : V), z = ρ (n x) φ - φ}

def whittakerValue {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (a : Kˣ → G)
    (ell : V →ₗ[ℂ] ℂ) (φ : V) (y : Kˣ) : ℂ := ell (ρ (a y) φ)

theorem character_trivial_near_zero {K : Type*} [NormedField K] [IsUltrametricDist K]
    (ψ : AddChar K Circle) (hc : Continuous ψ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : K, ‖x‖ < r → ψ x = 1 := by
  have he : ∀ᶠ x in 𝓝 (0 : K), ψ x ∈ Circle.centeredArc (Real.pi / 2) := by
    apply hc.continuousAt.eventually
    apply (Circle.isOpen_centeredArc _).mem_nhds
    rw [AddChar.map_zero_eq_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r, hr, fun x hx => ?_⟩
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro m hm
  rw [← AddChar.map_nsmul_eq_pow]
  apply hb
  simp only [dist_zero_right, nsmul_eq_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)) hx

theorem ordinaryDifferences_vanish_near_zero
    {K G V : Type*} [NormedField K] [IsUltrametricDist K] [Group G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (n : AddChar K G) (a : Kˣ → G)
    (hconj : ∀ (y : Kˣ) (x : K), a y * n x = n ((y : K) * x) * a y)
    (ψ : AddChar K Circle) (hc : Continuous ψ) (ell : V →ₗ[ℂ] ℂ)
    (hWh : ∀ (x : K) (φ : V), ell (ρ (n x) φ) = (ψ x : ℂ) * ell φ)
    (z : V) (hz : z ∈ ordinaryDifferences ρ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Kˣ, ‖(y : K)‖ < r → whittakerValue ρ a ell z y = 0 := by
  obtain ⟨s, hs, hchar⟩ := character_trivial_near_zero ψ hc
  induction hz using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨x, φ, rfl⟩ := hz
      refine ⟨s / (‖x‖ + 1), by positivity, ?_⟩
      intro y hy
      have hxy : ‖(y : K) * x‖ < s := by
        rw [norm_mul]
        have hh := (lt_div_iff₀ (by positivity : 0 < ‖x‖ + 1)).mp hy
        have := norm_nonneg (y : K)
        nlinarith
      have hcxy : (ψ ((y : K) * x) : ℂ) = 1 := by simp [hchar _ hxy]
      unfold whittakerValue
      rw [map_sub, map_sub]
      have heq : ell (ρ (a y) (ρ (n x) φ)) = (ψ ((y : K) * x) : ℂ) * ell (ρ (a y) φ) := by
        rw [← Module.End.mul_apply, ← map_mul, hconj, map_mul, Module.End.mul_apply, hWh]
      rw [heq, hcxy, one_mul, sub_self]
  | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      intros
      simp [whittakerValue]
  | add z w hz hw ihz ihw =>
      obtain ⟨r, hr, hzr⟩ := ihz
      obtain ⟨s, hs, hws⟩ := ihw
      refine ⟨min r s, lt_min hr hs, ?_⟩
      intro y hy
      simp only [whittakerValue, map_add]
      rw [show ell (ρ (a y) z) = 0 from hzr y (lt_of_lt_of_le hy (min_le_left _ _)),
        show ell (ρ (a y) w) = 0 from hws y (lt_of_lt_of_le hy (min_le_right _ _)), add_zero]
  | smul c z hz ih =>
      obtain ⟨r, hr, hzr⟩ := ih
      refine ⟨r, hr, ?_⟩
      intro y hy
      simp only [whittakerValue, map_smul]
      rw [show ell (ρ (a y) z) = 0 from hzr y hy, smul_zero]

theorem jacquet_eventual_recurrence
    {K G V : Type*} [NormedField K] [IsUltrametricDist K] [Group G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (n : AddChar K G) (a : Kˣ → G)
    (hconj : ∀ (y : Kˣ) (x : K), a y * n x = n ((y : K) * x) * a y)
    (p : Kˣ) (ha : ∀ y : Kˣ, a (y * p) = a y * a p)
    (α β : ℂ)
    (hJ : ∀ φ : V, ((ρ (a p) - α • LinearMap.id) *
      (ρ (a p) - β • LinearMap.id) : Module.End ℂ V) φ ∈ ordinaryDifferences ρ n)
    (ψ : AddChar K Circle) (hc : Continuous ψ) (ell : V →ₗ[ℂ] ℂ)
    (hWh : ∀ (x : K) (φ : V), ell (ρ (n x) φ) = (ψ x : ℂ) * ell φ)
    (φ : V) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Kˣ, ‖(y : K)‖ < r →
      whittakerValue ρ a ell φ (y * p * p) -
        (α + β) * whittakerValue ρ a ell φ (y * p) +
        (α * β) * whittakerValue ρ a ell φ y = 0 := by
  obtain ⟨r, hr, hvan⟩ := ordinaryDifferences_vanish_near_zero ρ n a hconj ψ hc ell hWh
    _ (hJ φ)
  refine ⟨r, hr, ?_⟩
  intro y hy
  have hzero := hvan y hy
  simp only [whittakerValue, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul] at hzero
  have h1 : ell (ρ (a y) (ρ (a p) φ)) = whittakerValue ρ a ell φ (y * p) := by
    simp [whittakerValue, ha, map_mul, Module.End.mul_apply]
  have h2 : ell (ρ (a y) (ρ (a p) (ρ (a p) φ))) =
      whittakerValue ρ a ell φ (y * p * p) := by
    simp [whittakerValue, ha, map_mul, Module.End.mul_apply]
  change ell (ρ (a y) (ρ (a p) (ρ (a p) φ))) -
      α * ell (ρ (a y) (ρ (a p) φ)) -
      β * (ell (ρ (a y) (ρ (a p) φ)) - α * ell (ρ (a y) φ)) = 0 at hzero
  rw [h1, h2] at hzero
  unfold whittakerValue at *
  linear_combination hzero

theorem distinct_root_recurrence_formula (u : ℕ → ℂ) (α β : ℂ)
    (hne : α ≠ β)
    (hrec : ∀ n : ℕ, u (n + 2) - (α + β) * u (n + 1) + α * β * u n = 0)
    (n : ℕ) :
    u n = ((u 1 - β * u 0) / (α - β)) * α ^ n +
      ((α * u 0 - u 1) / (α - β)) * β ^ n := by
  have hnz : α - β ≠ 0 := sub_ne_zero.mpr hne
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, mul_one]
    field_simp
    ring
  | one =>
    simp only [pow_one]
    field_simp
    ring
  | more n ih0 ih1 =>
    have hh := hrec n
    rw [ih0, ih1] at hh
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    linear_combination hh

theorem distinct_root_recurrence_uniform_bound (u : ℕ → ℂ) (α β : ℂ)
    (hne : α ≠ β) (hnorm : ‖β‖ ≤ ‖α‖)
    (hrec : ∀ n : ℕ, u (n + 2) - (α + β) * u (n + 1) + α * β * u n = 0)
    (H : ℝ) (hH : 0 ≤ H) (h0 : ‖u 0‖ ≤ H) (h1 : ‖u 1‖ ≤ H)
    (n : ℕ) :
    ‖u n‖ ≤ ((2 + ‖α‖ + ‖β‖) * H / ‖α - β‖) * ‖α‖ ^ n := by
  have hd : 0 < ‖α - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hA : ‖(u 1 - β * u 0) / (α - β)‖ ≤ (H + ‖β‖ * H) / ‖α - β‖ := by
    rw [norm_div]
    apply div_le_div_of_nonneg_right _ hd.le
    calc
      _ ≤ ‖u 1‖ + ‖β * u 0‖ := norm_sub_le _ _
      _ = ‖u 1‖ + ‖β‖ * ‖u 0‖ := by rw [norm_mul]
      _ ≤ _ := by gcongr
  have hB : ‖(α * u 0 - u 1) / (α - β)‖ ≤ (‖α‖ * H + H) / ‖α - β‖ := by
    rw [norm_div]
    apply div_le_div_of_nonneg_right _ hd.le
    calc
      _ ≤ ‖α * u 0‖ + ‖u 1‖ := norm_sub_le _ _
      _ = ‖α‖ * ‖u 0‖ + ‖u 1‖ := by rw [norm_mul]
      _ ≤ _ := by gcongr
  rw [distinct_root_recurrence_formula u α β hne hrec n]
  calc
    _ ≤ ‖((u 1 - β * u 0) / (α - β)) * α ^ n‖ +
        ‖((α * u 0 - u 1) / (α - β)) * β ^ n‖ := norm_add_le _ _
    _ = ‖(u 1 - β * u 0) / (α - β)‖ * ‖α‖ ^ n +
        ‖(α * u 0 - u 1) / (α - β)‖ * ‖β‖ ^ n := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
    _ ≤ ((H + ‖β‖ * H) / ‖α - β‖) * ‖α‖ ^ n +
        ((‖α‖ * H + H) / ‖α - β‖) * ‖α‖ ^ n := by
      gcongr
    _ = _ := by ring

theorem whittakerValue_locallyConstant
    {K G V : Type*} [Field K] [TopologicalSpace K] [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hsmooth : ∀ φ : V, IsLocallyConstant (fun g : G => ρ g φ))
    (a : Kˣ → G) (ha : Continuous a) (ell : V →ₗ[ℂ] ℂ) (φ : V) :
    IsLocallyConstant (whittakerValue ρ a ell φ) := by
  exact ((hsmooth φ).comp ell).comp_continuous ha

theorem whittakerValue_compact_bound
    {K G V : Type*} [Field K] [TopologicalSpace K] [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hsmooth : ∀ φ : V, IsLocallyConstant (fun g : G => ρ g φ))
    (a : Kˣ → G) (ha : Continuous a) (ell : V →ₗ[ℂ] ℂ) (φ : V)
    (S : Set Kˣ) (hS : IsCompact S) :
    ∃ H : ℝ, 0 < H ∧ ∀ y ∈ S, ‖whittakerValue ρ a ell φ y‖ ≤ H := by
  obtain ⟨H, hH⟩ := hS.bddAbove_image
    ((whittakerValue_locallyConstant ρ hsmooth a ha ell φ).continuous.norm.continuousOn)
  refine ⟨max H 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro y hy
  exact (hH (Set.mem_image_of_mem _ hy)).trans (le_max_left _ _)

theorem generic_fixed_vector_support
    {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hsmooth : ∀ φ : V, IsLocallyConstant (fun g : G => ρ g φ))
    (n : AddChar (v.adicCompletion F) G) (hn : Continuous n)
    (a : (v.adicCompletion F)ˣ → G)
    (hconj : ∀ (y : (v.adicCompletion F)ˣ) (x : v.adicCompletion F),
      a y * n x = n ((y : v.adicCompletion F) * x) * a y)
    (ψ : AddChar (v.adicCompletion F) Circle) (hψ : ψ ≠ 1)
    (ell : V →ₗ[ℂ] ℂ)
    (hWh : ∀ (x : v.adicCompletion F) (φ : V),
      ell (ρ (n x) φ) = (ψ x : ℂ) * ell φ)
    (φ : V) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : (v.adicCompletion F)ˣ,
      M < ‖(y : v.adicCompletion F)‖ → whittakerValue ρ a ell φ y = 0 := by
  have ht : ∃ t : v.adicCompletion F, ψ t ≠ 1 := by
    by_contra! h
    apply hψ
    ext t
    simpa using congrArg (fun z : Circle => (z : ℂ)) (h t)
  obtain ⟨t, ht⟩ := ht
  have he : ∀ᶠ x in 𝓝 (0 : v.adicCompletion F), ρ (n x) φ = φ := by
    simpa using hn.continuousAt.eventually ((hsmooth φ).eventually_eq (n 0))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨‖t‖ / r + 1, by positivity, ?_⟩
  intro y hy
  have hyr : ‖t‖ / r < ‖(y : v.adicCompletion F)‖ := by linarith
  have hx : ‖t / (y : v.adicCompletion F)‖ < r := by
    rw [norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr y.ne_zero)).mpr
      (by simpa only [mul_comm] using (div_lt_iff₀ hr).mp hyr)
  have hfix := hball (show dist (t / (y : v.adicCompletion F)) 0 < r by simpa using hx)
  have heq : whittakerValue ρ a ell φ y = (ψ t : ℂ) * whittakerValue ρ a ell φ y := by
    calc
      whittakerValue ρ a ell φ y = ell (ρ (a y) (ρ (n (t / (y : v.adicCompletion F))) φ)) := by rw [hfix]; rfl
      _ = ell (ρ (a y * n (t / (y : v.adicCompletion F))) φ) := by simp [map_mul, Module.End.mul_apply]
      _ = ell (ρ (n t * a y) φ) := by rw [hconj, mul_div_cancel₀ t y.ne_zero]
      _ = (ψ t : ℂ) * whittakerValue ρ a ell φ y := by simp [map_mul, Module.End.mul_apply, hWh, whittakerValue]
  have ht' : (ψ t : ℂ) ≠ 1 := by
    intro h
    apply ht
    exact Subtype.ext h
  have hz : (1 - (ψ t : ℂ)) * whittakerValue ρ a ell φ y = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm ht'))

private theorem norm_annulus_isCompact {K : Type*} [NormedField K] [ProperSpace K] (l u : ℝ) (hl : 0 < l) :
    IsCompact {y : Kˣ | l ≤ ‖(y : K)‖ ∧ ‖(y : K)‖ ≤ u} := by
  have hc2 : IsCompact (MulOpposite.opHomeomorph.symm ⁻¹' Metric.closedBall (0 : K) l⁻¹) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr (isCompact_closedBall (0 : K) l⁻¹)
  have hc := (isCompact_closedBall (0 : K) u).prod hc2
  have hpre := Units.isClosedEmbedding_embedProduct.isCompact_preimage hc
  have heq : (Units.embedProduct K) ⁻¹'
      (Metric.closedBall (0 : K) u ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' Metric.closedBall (0 : K) l⁻¹)) =
      {y : Kˣ | l ≤ ‖(y : K)‖ ∧ ‖(y : K)‖ ≤ u} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall, dist_zero_right,
      Units.embedProduct, MulOpposite.unop_op]
    change (‖(y : K)‖ ≤ u ∧ ‖(↑y⁻¹ : K)‖ ≤ l⁻¹) ↔ (l ≤ ‖(y : K)‖ ∧ ‖(y : K)‖ ≤ u)
    rw [show ‖(↑y⁻¹ : K)‖ = ‖(y : K)‖⁻¹ by simp]
    have hy : 0 < ‖(y : K)‖ := norm_pos_iff.mpr y.ne_zero
    rw [inv_le_inv₀ hy hl]
    exact and_comm
  rwa [heq] at hpre

private theorem recurrence_decay {K : Type*} [NormedField K] (f : Kˣ → ℂ)
    (p : Kˣ) (α β : ℂ) (hp : ‖(p : K)‖ < 1)
    (hne : α ≠ β) (hnorm : ‖β‖ ≤ ‖α‖)
    (δ : ℝ) (hd : 0 < δ) (hα : ‖α‖ ≤ Real.rpow ‖(p : K)‖ δ)
    (r : ℝ) (hr : 0 < r)
    (hrec : ∀ y : Kˣ, ‖(y : K)‖ < r →
      f (y * p * p) - (α + β) * f (y * p) + α * β * f y = 0)
    (H : ℝ) (hH : 0 < H)
    (hbound : ∀ y : Kˣ, min (r / 2) 1 * ‖(p : K)‖ ^ 2 ≤ ‖(y : K)‖ →
      ‖(y : K)‖ ≤ 1 → ‖f y‖ ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Kˣ, ‖(y : K)‖ ≤ 1 →
      ‖f y‖ ≤ C * Real.rpow ‖(y : K)‖ δ := by
  let q := ‖(p : K)‖
  have hq : 0 < q := norm_pos_iff.mpr p.ne_zero
  let s := min (r / 2) 1
  have hs : 0 < s := lt_min (by positivity) zero_lt_one
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsr : s < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let D := (2 + ‖α‖ + ‖β‖) * H / ‖α - β‖
  have hden : 0 < ‖α - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hD : 0 < D := by dsimp [D]; positivity
  let L := Real.rpow (s * q) δ
  have hL : 0 < L := Real.rpow_pos_of_pos (mul_pos hs hq) _
  refine ⟨max H D / L, div_pos (lt_of_lt_of_le hH (le_max_left _ _)) hL, ?_⟩
  intro y hy
  have hyn : 0 < ‖(y : K)‖ := norm_pos_iff.mpr y.ne_zero
  have hql : q ≤ 1 := hp.le
  by_cases hys : ‖(y : K)‖ ≤ s
  · obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
      (div_pos hyn hs) ((div_le_one hs).mpr hys) hq hp
    let z := y / p ^ n
    have hz : ‖(z : K)‖ = ‖(y : K)‖ / q ^ n := by simp [z, q, norm_div, norm_pow]
    have hzlo : s * q < ‖(z : K)‖ := by
      rw [hz, lt_div_iff₀ (pow_pos hq n)]
      have hh := (lt_div_iff₀ hs).mp hnlo
      rw [pow_succ] at hh
      nlinarith
    have hzhi : ‖(z : K)‖ ≤ s := by
      rw [hz, div_le_iff₀ (pow_pos hq n)]
      have hh := (div_le_iff₀ hs).mp hnhi
      nlinarith
    have hzp : ‖((z * p : Kˣ) : K)‖ = ‖(z : K)‖ * q := by simp [q, norm_mul]
    have h0 : ‖f z‖ ≤ H := hbound z (by
      change s * q ^ 2 ≤ _
      have : q ^ 2 ≤ q := by nlinarith
      nlinarith) (hzhi.trans hs1)
    have h1 : ‖f (z * p)‖ ≤ H := hbound (z * p) (by
      rw [hzp]
      change s * q ^ 2 ≤ _
      nlinarith) (by rw [hzp]; nlinarith)
    have hrec' : ∀ k : ℕ,
        f (z * p ^ (k + 2)) - (α + β) * f (z * p ^ (k + 1)) +
          α * β * f (z * p ^ k) = 0 := by
      intro k
      have hzk : ‖((z * p ^ k : Kˣ) : K)‖ < r := by
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
        have hk : q ^ k ≤ 1 := pow_le_one₀ hq.le hp.le
        have : ‖(z : K)‖ * q ^ k ≤ s := by nlinarith [norm_nonneg (z : K)]
        exact this.trans_lt hsr
      simpa only [pow_succ, mul_assoc] using hrec (z * p ^ k) hzk
    have hb := distinct_root_recurrence_uniform_bound (fun k => f (z * p ^ k))
      α β hne hnorm hrec' H hH.le (by simpa using h0) (by simpa using h1) n
    have hzy : z * p ^ n = y := div_mul_cancel _ _
    rw [hzy] at hb
    have hpow : ‖α‖ ^ n ≤ (Real.rpow q δ) ^ n := pow_le_pow_left₀ (norm_nonneg α) hα n
    have hscale : L * (Real.rpow q δ) ^ n ≤ Real.rpow ‖(y : K)‖ δ := by
      have hh : s * q * q ^ n ≤ ‖(y : K)‖ := by
        have := (lt_div_iff₀ hs).mp hnlo
        rw [pow_succ] at this
        nlinarith
      have hh' := Real.rpow_le_rpow (by positivity : 0 ≤ s * q * q ^ n) hh hd.le
      have hpr : (q ^ n) ^ δ = (q ^ δ) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, mul_comm, Real.rpow_mul hq.le,
          Real.rpow_natCast]
      rw [Real.mul_rpow (by positivity) (by positivity), hpr] at hh'
      exact hh'
    have hC : D * (Real.rpow q δ) ^ n ≤ max H D / L * Real.rpow ‖(y : K)‖ δ := by
      have he : max H D / L * Real.rpow ‖(y : K)‖ δ =
          (max H D * Real.rpow ‖(y : K)‖ δ) / L := by ring
      rw [he]
      apply (le_div_iff₀ hL).mpr
      calc
        D * (Real.rpow q δ) ^ n * L = D * (L * (Real.rpow q δ) ^ n) := by ring
        _ ≤ max H D * Real.rpow ‖(y : K)‖ δ :=
          mul_le_mul (le_max_right H D) hscale (mul_nonneg hL.le (pow_nonneg (Real.rpow_pos_of_pos hq δ).le n)) (le_trans hD.le (le_max_right H D))
        _ = (max H D * Real.rpow ‖(y : K)‖ δ) := rfl
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hD.le).trans hC)
  · have hsy : s ≤ ‖(y : K)‖ := (not_le.mp hys).le
    have hb := hbound y (by
      change s * q ^ 2 ≤ _
      have : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hp.le
      nlinarith) hy
    have hLy : L ≤ Real.rpow ‖(y : K)‖ δ := by
      apply Real.rpow_le_rpow (by positivity) _ hd.le
      nlinarith
    calc
      ‖f y‖ ≤ H := hb
      _ ≤ max H D := le_max_left _ _
      _ = max H D / L * L := (div_mul_cancel₀ _ hL.ne').symm
      _ ≤ max H D / L * Real.rpow ‖(y : K)‖ δ := by gcongr

private theorem jacquet_roots_bounds (Q : ℕ) (hQ : (1 : ℝ) < Q) (δ : ℝ) (hδ : δ < 1 / 3) :
    let α : ℂ := (Q : ℂ)⁻¹
    let β : ℂ := ((Q : ℂ) ^ 2)⁻¹
    α ≠ β ∧ ‖β‖ ≤ ‖α‖ ∧
      ‖α‖ ≤ Real.rpow ((Q : ℝ)⁻¹ ^ 3) δ := by
  dsimp only
  have hQ0 : 0 < (Q : ℝ) := by linarith
  let t : ℝ := (Q : ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr hQ0
  have ht1 : t < 1 := (inv_lt_one₀ hQ0).mpr hQ
  have ha : ‖(Q : ℂ)⁻¹‖ = t := by simp [norm_inv, t]
  have hb : ‖((Q : ℂ) ^ 2)⁻¹‖ = t ^ 2 := by simp [norm_inv, norm_pow, t, inv_pow]
  constructor
  · intro he
    have hn := congrArg norm he
    rw [ha, hb] at hn
    nlinarith
  constructor
  · rw [ha, hb]; nlinarith
  · rw [ha]
    change t ≤ (t ^ 3).rpow δ
    have hp : (t ^ 3 : ℝ) ^ δ = t ^ (3 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    change t ≤ (t ^ 3 : ℝ) ^ δ
    rw [hp]
    calc
      t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (3 * δ) := Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)

theorem generic_fixed_vector_small_norm
    {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hsmooth : ∀ φ : V, IsLocallyConstant (fun g : G => ρ g φ))
    (n : AddChar (v.adicCompletion F) G) (hn : Continuous n)
    (a : (v.adicCompletion F)ˣ → G) (ha : Continuous a)
    (hconj : ∀ (y : (v.adicCompletion F)ˣ) (x : v.adicCompletion F),
      a y * n x = n ((y : v.adicCompletion F) * x) * a y)
    (π : (v.adicCompletion F)ˣ)
    (hπ : ‖(π : v.adicCompletion F)‖ = (v.asIdeal.absNorm : ℝ)⁻¹)
    (haCube : ∀ y : (v.adicCompletion F)ˣ, a (y * π ^ 3) = a y * a (π ^ 3))
    (hJacquet : ∀ φ : V,
      ((ρ (a (π ^ 3)) - ((v.asIdeal.absNorm : ℂ)⁻¹) • LinearMap.id) *
        (ρ (a (π ^ 3)) - (((v.asIdeal.absNorm : ℂ) ^ 2)⁻¹) • LinearMap.id) :
          Module.End ℂ V) φ ∈ ordinaryDifferences ρ n)
    (ψ : AddChar (v.adicCompletion F) Circle) (hψcont : Continuous ψ)
    (ell : V →ₗ[ℂ] ℂ)
    (hWh : ∀ (x : v.adicCompletion F) (φ : V),
      ell (ρ (n x) φ) = (ψ x : ℂ) * ell φ)
    (φ : V) (δ : ℝ) (hδ : 0 < δ) (hδthird : δ < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : (v.adicCompletion F)ˣ,
      0 < ‖(y : v.adicCompletion F)‖ → ‖(y : v.adicCompletion F)‖ ≤ 1 →
      ‖whittakerValue ρ a ell φ y‖ ≤ C * Real.rpow ‖(y : v.adicCompletion F)‖ δ := by
  have hQ : (1 : ℝ) < v.asIdeal.absNorm := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨hne, hnorm, hroot⟩ := jacquet_roots_bounds v.asIdeal.absNorm hQ δ hδthird
  have hp : ‖((π ^ 3 : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ < 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow, hπ]
    have hQ0 : 0 < (v.asIdeal.absNorm : ℝ) := by linarith
    have hi : 0 < (v.asIdeal.absNorm : ℝ)⁻¹ := inv_pos.mpr hQ0
    have hi1 : (v.asIdeal.absNorm : ℝ)⁻¹ < 1 := (inv_lt_one₀ hQ0).mpr hQ
    exact pow_lt_one₀ hi.le hi1 (by decide : 3 ≠ 0)
  obtain ⟨r, hr, hrec⟩ := jacquet_eventual_recurrence ρ n a hconj (π ^ 3) haCube
    ((v.asIdeal.absNorm : ℂ)⁻¹) (((v.asIdeal.absNorm : ℂ) ^ 2)⁻¹)
    hJacquet ψ hψcont ell hWh φ
  let l : ℝ := min (r / 2) 1 * ‖((π ^ 3 : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ ^ 2
  have hl : 0 < l := by
    have hh : 0 < ‖((π ^ 3 : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ :=
      norm_pos_iff.mpr (π ^ 3).ne_zero
    exact mul_pos
      (lt_min_iff.mpr ⟨div_pos hr (by norm_num), zero_lt_one⟩) (pow_pos hh 2)
  obtain ⟨H, hH, hbound⟩ := whittakerValue_compact_bound ρ hsmooth a ha ell φ
    {y | l ≤ ‖(y : v.adicCompletion F)‖ ∧ ‖(y : v.adicCompletion F)‖ ≤ 1}
    (norm_annulus_isCompact l 1 hl)
  obtain ⟨C, hC, hdec⟩ := recurrence_decay (whittakerValue ρ a ell φ) (π ^ 3)
    ((v.asIdeal.absNorm : ℂ)⁻¹) (((v.asIdeal.absNorm : ℂ) ^ 2)⁻¹)
    hp hne hnorm δ hδ (by simpa only [Units.val_pow_eq_pow_val, norm_pow, hπ] using hroot)
    r hr hrec H hH (fun y hy hy1 => hbound y ⟨hy, hy1⟩)
  exact ⟨C, hC, fun y _ hy => hdec y hy⟩

end DedekindZetaZeroFree.KPFiniteLocal

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.Subrepresentations
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Subrepresentation.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

namespace ContRepresentation

section Restriction

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]

def subrepresentation (π : ContRepresentation R G V) (W : Submodule R V)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : ContRepresentation R G W :=
  .ofMonoidHom
    { toFun g := (π g).restrict (hW g)
      map_one' := by ext v; simp
      map_mul' g h := by ext v; simp }

variable {π : ContRepresentation R G V} {W : Submodule R V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

@[simp]
theorem coe_subrepresentation_apply (g : G) (v : W) :
    ((subrepresentation π W hW g v : W) : V) = π g (v : V) :=
  (rfl)

@[simp]
theorem toRepresentation_subrepresentation : (subrepresentation π W hW).toRepresentation
      = π.toRepresentation.subrepresentation W fun g _ hv => hW g _ hv := by
  rfl

end Restriction

end ContRepresentation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.UnitaryActions
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Unitary/Basic.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

/-
https://github.com/TauCetiProject/TauCetiRoadmap/blob/roadmap/representation-theory/TauCetiRoadmap/RepresentationTheory/CompactGroups/README.md
Daniel Bump, Lie Groups, second edition, Chapters 2–4.
-/

open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

namespace ContRepresentation

variable {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]

private theorem self_inv_apply (π : ContRepresentation R G V) (g : G) (v : V) :
    π g (π g⁻¹ v) = v :=
  Representation.self_inv_apply π.toRepresentation g v

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

def IsUnitary (π : ContRepresentation 𝕜 G V) : Prop :=
  ∀ g v w, ⟪π g v, π g w⟫_𝕜 = ⟪v, w⟫_𝕜

theorem isUnitary_iff_norm_map (π : ContRepresentation 𝕜 G V) :
    IsUnitary π ↔ ∀ g v, ‖π g v‖ = ‖v‖ := by
  constructor
  · intro hπ g
    exact (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ g)
  · intro hπ g
    exact (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hπ g)

namespace IsUnitary

variable {π : ContRepresentation 𝕜 G V}

@[simp]
theorem inner_map_map (hπ : IsUnitary π) (g : G) (v w : V) :
    ⟪π g v, π g w⟫_𝕜 = ⟪v, w⟫_𝕜 :=
  hπ g v w

@[simp]
theorem norm_map (hπ : IsUnitary π) (g : G) (v : V) :
    ‖π g v‖ = ‖v‖ :=
  (isUnitary_iff_norm_map π).mp hπ g v

section

variable [CompleteSpace V]

theorem adjoint_comp_self (hπ : IsUnitary π) (g : G) :
    (ContinuousLinearMap.adjoint (π g)).comp (π g) = 1 :=
  (π g).inner_map_map_iff_adjoint_comp_self.mp (hπ g)

end

end IsUnitary

end Monoid

section Group

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable {π : ContRepresentation 𝕜 G V}

namespace IsUnitary

omit [CompleteSpace V] in

theorem inner_map_left (hπ : IsUnitary π) (g : G) (v w : V) :
    ⟪π g v, w⟫_𝕜 = ⟪v, π g⁻¹ w⟫_𝕜 := by
  simpa only [ContRepresentation.self_inv_apply] using hπ.inner_map_map g v (π g⁻¹ w)

omit [CompleteSpace V] in

theorem inner_map_right (hπ : IsUnitary π) (g : G) (v w : V) :
    ⟪v, π g w⟫_𝕜 = ⟪π g⁻¹ v, w⟫_𝕜 := by
  simpa only [ContRepresentation.self_inv_apply] using hπ.inner_map_map g (π g⁻¹ v) w

@[simp]
theorem adjoint_eq_inv (hπ : IsUnitary π) (g : G) :
    ContinuousLinearMap.adjoint (π g) = π g⁻¹ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  simpa using hπ.inner_map_left g⁻¹ v w

end IsUnitary

end Group

end ContRepresentation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.MatrixCoefficients
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/MatrixCoefficient.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open scoped InnerProductSpace

namespace DedekindZetaZeroFree.TauCeti

namespace ContRepresentation

section Coefficients

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

noncomputable def matrixCoeff (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (v w : V) : C(G, 𝕜) where
  toFun g := ⟪π g v, w⟫_𝕜
  continuous_toFun := by fun_prop

@[simp]
theorem matrixCoeff_apply (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (v w : V) (g : G) :
    matrixCoeff π hπ v w g = ⟪π g v, w⟫_𝕜 :=
  (rfl)

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

@[simp]
theorem matrixCoeff_zero_left (w : V) : matrixCoeff π hπ 0 w = 0 := by
  ext g
  simp

@[simp]
theorem matrixCoeff_zero_right (v : V) : matrixCoeff π hπ v 0 = 0 := by
  ext g
  simp

@[simp]
theorem matrixCoeff_add_left (v₁ v₂ w : V) :
    matrixCoeff π hπ (v₁ + v₂) w = matrixCoeff π hπ v₁ w + matrixCoeff π hπ v₂ w := by
  ext g
  simp [inner_add_left]

@[simp]
theorem matrixCoeff_add_right (v w₁ w₂ : V) :
    matrixCoeff π hπ v (w₁ + w₂) = matrixCoeff π hπ v w₁ + matrixCoeff π hπ v w₂ := by
  ext g
  simp [inner_add_right]

@[simp]
theorem matrixCoeff_smul_left (c : 𝕜) (v w : V) :
    matrixCoeff π hπ (c • v) w = (starRingEnd 𝕜) c • matrixCoeff π hπ v w := by
  ext g
  simp [inner_smul_left]

@[simp]
theorem matrixCoeff_smul_right (v : V) (c : 𝕜) (w : V) :
    matrixCoeff π hπ v (c • w) = c • matrixCoeff π hπ v w := by
  ext g
  simp [inner_smul_right]

noncomputable def matrixCoeffₛₗ : V →ₗ⋆[𝕜] V →ₗ[𝕜] C(G, 𝕜) where
  toFun v :=
    { toFun := matrixCoeff π hπ v
      map_add' := matrixCoeff_add_right π hπ v
      map_smul' := matrixCoeff_smul_right π hπ v }
  map_add' v₁ v₂ := LinearMap.ext fun w ↦ matrixCoeff_add_left π hπ v₁ v₂ w
  map_smul' c v := LinearMap.ext fun w ↦ matrixCoeff_smul_left π hπ c v w

@[simp]
theorem matrixCoeffₛₗ_apply_apply (v w : V) :
    matrixCoeffₛₗ π hπ v w = matrixCoeff π hπ v w :=
  (rfl)

theorem matrixCoeff_apply_mul_right (v w : V) (g g₀ : G) :
    matrixCoeff π hπ v w (g * g₀) = matrixCoeff π hπ (π g₀ v) w g := by
  simp [map_mul]

@[simp]
theorem matrixCoeff_trivial (v w : V) :
    matrixCoeff (ContRepresentation.trivial 𝕜 G V) continuous_const v w =
      ContinuousMap.const G ⟪v, w⟫_𝕜 := by
  ext g
  simp
  rfl

@[simp]
theorem matrixCoeff_restrict {H : Type*} [Monoid H] [TopologicalSpace H] (φ : H →* G)
    (hφ : Continuous φ) (v w : V) :
    matrixCoeff (π.restrict φ) (hπ.comp hφ) v w = (matrixCoeff π hπ v w).comp ⟨φ, hφ⟩ := by
  ext h
  simp

end Coefficients

section TranslationRight

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

@[simp]
theorem matrixCoeff_comp_mulRight (v w : V) (g₀ : G) :
    (matrixCoeff π hπ v w).comp (ContinuousMap.mulRight g₀) = matrixCoeff π hπ (π g₀ v) w :=
  ContinuousMap.ext fun g ↦ matrixCoeff_apply_mul_right π hπ v w g g₀

end TranslationRight

section Group

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

variable {π : ContRepresentation 𝕜 G V}

theorem matrixCoeff_apply_mul_left (hπ : Continuous π) (hunitary : IsUnitary π) (v w : V)
    (g₀ g : G) :
    matrixCoeff π hπ v w (g₀ * g) = matrixCoeff π hπ v (π g₀⁻¹ w) g := by
  have hmul : π (g₀ * g) v = π g₀ (π g v) := by simp [map_mul]
  rw [matrixCoeff_apply, matrixCoeff_apply, hmul, hunitary.inner_map_left]

theorem matrixCoeff_apply_inv (hπ : Continuous π) (hunitary : IsUnitary π) (v w : V) (g : G) :
    matrixCoeff π hπ v w g⁻¹ = (starRingEnd 𝕜) (matrixCoeff π hπ w v g) := by
  rw [matrixCoeff_apply, matrixCoeff_apply, hunitary.inner_map_left, inv_inv, inner_conj_symm]

@[simp]
theorem matrixCoeff_comp_mulLeft [SeparatelyContinuousMul G] (hπ : Continuous π)
    (hunitary : IsUnitary π) (v w : V) (g₀ : G) :
    (matrixCoeff π hπ v w).comp (ContinuousMap.mulLeft g₀) = matrixCoeff π hπ v (π g₀⁻¹ w) :=
  ContinuousMap.ext fun g ↦ matrixCoeff_apply_mul_left hπ hunitary v w g₀ g

@[simp]
theorem star_matrixCoeff [ContinuousInv G] (hπ : Continuous π) (hunitary : IsUnitary π) (v w : V) :
    star (matrixCoeff π hπ v w) =
      (matrixCoeff π hπ w v).comp ⟨Inv.inv, continuous_inv⟩ :=
  ContinuousMap.ext fun g ↦ (matrixCoeff_apply_inv hπ hunitary w v g).symm

end Group

end ContRepresentation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.ClassicalGroups.StandardAndDual
section






/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/ClassicalGroups/Standard.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open Matrix

universe u

namespace DedekindZetaZeroFree.TauCeti

variable (k : Type u) (n : ℕ)

section CommRing

variable [CommRing k]

def stdRep : Representation k (GL (Fin n) k) (Fin n → k) :=
  (Units.coeHom ((Fin n → k) →ₗ[k] (Fin n → k))).comp
    Matrix.GeneralLinearGroup.toLin.toMonoidHom

@[simp]
theorem stdRep_apply (g : GL (Fin n) k) :
    stdRep k n g = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) k) :=
  Matrix.GeneralLinearGroup.coe_toLin g

theorem stdRep_apply_apply (g : GL (Fin n) k) (v : Fin n → k) :
    stdRep k n g v = (g : Matrix (Fin n) (Fin n) k) *ᵥ v := by
  rw [stdRep_apply, Matrix.mulVecLin_apply]

end CommRing

section Field

variable [Field k]

@[simp]
theorem char_stdRep (g : GL (Fin n) k) :
    (stdRep k n).character g = Matrix.trace (g : Matrix (Fin n) (Fin n) k) := by
  rw [Representation.character, stdRep_apply, ← Matrix.toLin'_apply']
  exact Matrix.trace_toLin'_eq (g : Matrix (Fin n) (Fin n) k)

end Field

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.ClassicalGroups.StandardDiagonalAction
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/ClassicalGroups/Diagonal.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

/-
https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/RepresentationTheory/ClassicalGroups/README.md
W. Fulton and J. Harris, Representation Theory: A First Course (1991), Lecture 15.
-/

open Matrix

universe u

namespace DedekindZetaZeroFree.TauCeti

variable {k : Type u} [CommRing k] {n : ℕ}

@[simp↓]
theorem stdRep_diagGL_apply (t : Fin n → kˣ) (v : Fin n → k) (i : Fin n) :
    stdRep k n (diagGL t) v i = (t i : k) * v i := by
  rw [stdRep_apply_apply, diagGL_coe]
  exact Matrix.mulVec_diagonal _ _ _

@[simp↓]
theorem stdRep_diagGL_apply_basisFun (t : Fin n → kˣ) (i : Fin n) :
    stdRep k n (diagGL t) (Pi.basisFun k (Fin n) i) =
      (t i : k) • Pi.basisFun k (Fin n) i := by
  ext j
  rw [stdRep_diagGL_apply]
  by_cases hji : j = i
  · subst j
    simp
  · simp [Pi.basisFun_apply, hji]

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Subrepresentations.Restriction
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Subrepresentation.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

namespace Subrepresentation

variable {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W}

@[simp]
lemma mem_toSubmodule {ρ' : Subrepresentation ρ} {v : W} : v ∈ ρ'.toSubmodule ↔ v ∈ ρ' := Iff.rfl

@[simp]
lemma toSubmodule_bot : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl

@[simp]
lemma toSubmodule_top : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl

instance instNontrivial [Nontrivial W] : Nontrivial (Subrepresentation ρ) :=
  ⟨⟨⊥, ⊤, fun hc => _root_.bot_ne_top (α := Submodule A W) (by
    rw [← toSubmodule_bot (ρ := ρ), ← toSubmodule_top (ρ := ρ), hc])⟩⟩

@[simp]
lemma toSubmodule_le_toSubmodule {ρ₁ ρ₂ : Subrepresentation ρ} :
    ρ₁.toSubmodule ≤ ρ₂.toSubmodule ↔ ρ₁ ≤ ρ₂ := Iff.rfl

@[simp]
lemma toSubmodule_lt_toSubmodule {ρ₁ ρ₂ : Subrepresentation ρ} :
    ρ₁.toSubmodule < ρ₂.toSubmodule ↔ ρ₁ < ρ₂ := by
  simp only [lt_iff_le_not_ge, toSubmodule_le_toSubmodule]

@[simp]
theorem isCompl_toSubmodule {ρ₁ ρ₂ : Subrepresentation ρ} :
    IsCompl ρ₁.toSubmodule ρ₂.toSubmodule ↔ IsCompl ρ₁ ρ₂ := by
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← toSubmodule_inf, ← toSubmodule_sup,
    ← toSubmodule_bot (ρ := ρ), ← toSubmodule_top (ρ := ρ), toSubmodule_injective.eq_iff]

theorem toRepresentation_apply (S : Subrepresentation ρ) (g : G) :
    S.toRepresentation g = (ρ g).restrict (S.apply_mem_toSubmodule g) :=
  rfl

@[simp]
theorem coe_toRepresentation_asAlgebraHom_apply {k H V : Type*} [CommSemiring k] [Monoid H]
    [AddCommMonoid V] [Module k V] {σ : Representation k H V} (S : Subrepresentation σ)
    (a : MonoidAlgebra k H) (x : S.toSubmodule) :
    ((S.toRepresentation.asAlgebraHom a x : S.toSubmodule) : V) =
      σ.asAlgebraHom a (x : V) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simpa only [map_add, LinearMap.add_apply, Submodule.coe_add] using
        congrArg₂ (fun u v => u + v) ha hb
  | single g r =>
      simp only [Representation.asAlgebraHom_single]
      congr 1

section AsSubmodule

open scoped MonoidAlgebra

variable {A G W : Type*} [CommRing A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

@[simp]
theorem isSimpleModule_asSubmodule_iff {σ : Subrepresentation ρ} :
    IsSimpleModule A[G] σ.asSubmodule ↔ IsAtom σ :=
  isSimpleModule_iff_isAtom.trans (subrepresentationSubmoduleOrderIso.isAtom_iff σ)

end AsSubmodule

section Splitting

variable {A G W : Type*} [Ring A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

noncomputable def equivProdOfIsCompl {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂) :
    ρ.Equiv (ρ₁.toRepresentation.prod ρ₂.toRepresentation) :=
  (Representation.Equiv.mk
    (Submodule.prodEquivOfIsCompl ρ₁.toSubmodule ρ₂.toSubmodule (isCompl_toSubmodule.mpr h))
    fun g => LinearMap.ext fun v => by
      simp [toRepresentation_apply]).symm

@[simp]
theorem equivProdOfIsCompl_apply {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂) (v : W) :
    equivProdOfIsCompl h v =
      (Submodule.prodEquivOfIsCompl ρ₁.toSubmodule ρ₂.toSubmodule
        (isCompl_toSubmodule.mpr h)).symm v :=

  (rfl)

@[simp]
theorem equivProdOfIsCompl_symm_apply {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (v : ρ₁.toSubmodule × ρ₂.toSubmodule) :
    (equivProdOfIsCompl h).symm v = (v.1 : W) + (v.2 : W) :=

  (rfl)

end Splitting

end Subrepresentation

namespace MonoidHom

variable {k : Type*} [Semiring k] {H K : Type*} [Monoid H] [Monoid K]
  {V : Type*} [AddCommMonoid V] [Module k V]

def resSubrepresentationOrderIso (f : H →* K) (hf : Function.Surjective f)
    (ρ : Representation k K V) :
    Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun h v hv ↦ by
        obtain ⟨g, rfl⟩ := hf h
        exact S.apply_mem_toSubmodule g hv }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun h v hv ↦ S.apply_mem_toSubmodule (f h) hv }
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := by rfl

@[simp]
theorem resSubrepresentationOrderIso_apply_toSubmodule (f : H →* K) (hf : Function.Surjective f)
    (ρ : Representation k K V) (S : Subrepresentation (ρ.comp f)) :
    (MonoidHom.resSubrepresentationOrderIso f hf ρ S).toSubmodule = S.toSubmodule :=
  (rfl)

@[simp]
theorem resSubrepresentationOrderIso_symm_apply_toSubmodule (f : H →* K)
    (hf : Function.Surjective f) (ρ : Representation k K V) (S : Subrepresentation ρ) :
    ((MonoidHom.resSubrepresentationOrderIso f hf ρ).symm S).toSubmodule = S.toSubmodule :=
  (rfl)

end MonoidHom

section Irreducible

variable {k : Type*} [Field k] {H K : Type*} [Monoid H] [Monoid K]
  {V : Type*} [AddCommGroup V] [Module k V]

@[simp]
theorem MonoidHom.isIrreducible_comp_surjective_iff (f : H →* K) (hf : Function.Surjective f)
    (ρ : Representation k K V) :
    Representation.IsIrreducible (ρ.comp f) ↔ Representation.IsIrreducible ρ :=
  (f.resSubrepresentationOrderIso hf ρ).isSimpleOrder_iff

@[simp]
theorem MulEquiv.isIrreducible_comp_equiv_iff (e : H ≃* K) (ρ : Representation k K V) :
    Representation.IsIrreducible (ρ.comp (e : H →* K)) ↔ Representation.IsIrreducible ρ :=
  e.toMonoidHom.isIrreducible_comp_surjective_iff e.surjective ρ

end Irreducible

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.FiniteDimensional.CharactersAndKernels
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/FDRep.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

universe u v w

namespace Representation

@[simp]
theorem char_trivial {k : Type u} {G : Type v} {V : Type w} [Field k] [Monoid G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (g : G) :
    (trivial k G V).character g = Module.finrank k V := by
  have hone : trivial k G V g = 1 :=
    LinearMap.ext fun v => by rw [trivial_apply, Module.End.one_apply]
  rw [character, hone, LinearMap.trace_one]

@[simp]
theorem char_prod {k : Type u} {G : Type v} {V W : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g := by
  have hg : (ρ.prod σ) g = LinearMap.prodMap (ρ g) (σ g) := rfl
  rw [character, character, character, hg]
  exact LinearMap.trace_prodMap' (ρ g) (σ g)

end Representation

namespace Subrepresentation

@[simp]
theorem char_add_eq_of_isCompl {k : Type u} {G : Type v} {V : Type w} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k G V}
    {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂) :
    ρ₁.toRepresentation.character + ρ₂.toRepresentation.character = ρ.character := by
  funext g
  rw [Pi.add_apply, ← Representation.char_prod, Representation.char_iso (equivProdOfIsCompl h)]

end Subrepresentation

namespace FDRep

open CategoryTheory

instance (priority := 100) forget₂Rep {R : Type u} [Ring R] {G : Type v} [Monoid G] :
    HasForget₂ (FDRep R G) (Rep R G) where
  forget₂ := (forget₂ (FGModuleCat R) (ModuleCat R)).mapAction G ⋙ Rep.ActionToRep R G

@[simp]
theorem character_of_trivial {k : Type u} {G : Type v} [Field k] [Monoid G] (g : G) :
    (FDRep.of (Representation.trivial k G k)).character g = 1 := by
  rw [FDRep.character, FDRep.of_ρ']

  exact (Representation.char_trivial g).trans (by simp)

@[simp]
theorem character_actionRes {k : Type u} {G : Type v} {H : Type w} [Field k] [Monoid G]
    [Monoid H] (V : FDRep k G) (phi : H →* G) (h : H) :
    FDRep.character ((Action.res (FGModuleCat k) phi).obj V) h = V.character (phi h) :=
  (rfl)

instance moduleFinite_forget₂_obj {R : Type u} {G : Type v} [Ring R] [Monoid G]
    (A : FDRep R G) : Module.Finite R ((forget₂ (FDRep R G) (Rep R G)).obj A) :=
  inferInstanceAs (Module.Finite R A.V)

@[simp]
theorem finrank_forget₂_obj {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (A : FDRep R G) :
    Module.finrank R ((forget₂ (FDRep R G) (Rep R G)).obj A) = Module.finrank R A :=
  rfl

@[simp]
theorem character_forget₂_obj {k : Type u} {G : Type v} [Field k] [Monoid G] (A : FDRep k G)
    (g : G) : ((forget₂ (FDRep k G) (Rep k G)).obj A).ρ.character g = A.character g := by
  rw [FDRep.character, Representation.character, FDRep.forget₂_ρ]

  rfl

@[simp]
theorem character_ρ {k : Type u} {G : Type v} [Field k] [Monoid G] (A : FDRep k G) (g : G) :
    Representation.character A.ρ g = A.character g :=
  rfl

@[simp]
theorem character_of {k : Type u} {G : Type v} {V : Type u} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (rho : Representation k G V) :
    (FDRep.of rho).character = rho.character :=
  rfl

@[simp]
theorem of_ρ_eq_self {R : Type u} {G : Type v} [CommRing R] [Monoid G] (A : FDRep R G) :
    FDRep.of A.ρ = A := (rfl)

instance forget₂_additive {R : Type u} {G : Type v} [CommRing R] [Monoid G] :
    (forget₂ (FDRep R G) (Rep R G)).Additive where
  map_add := by
    intros
    apply Rep.hom_ext
    ext x

    rfl

section Biproduct

open CategoryTheory Limits

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

private theorem trace_comp_of_retraction {X B : FDRep k G} (i : X ⟶ B) (p : B ⟶ X)
    (h : i ≫ p = 𝟙 X) (g : G) :
    LinearMap.trace k B ((B.ρ g ∘ₗ i.hom.hom.hom) ∘ₗ p.hom.hom.hom) = X.character g := by

  have hcomm : i.hom.hom.hom ∘ₗ X.ρ g = B.ρ g ∘ₗ i.hom.hom.hom := by
    simpa using congrArg (fun t : X.V ⟶ B.V => t.hom.hom) (i.comm g)

  have hpi : p.hom.hom.hom ∘ₗ i.hom.hom.hom = LinearMap.id := by
    simpa using congrArg (fun t : X ⟶ X => t.hom.hom.hom) h
  rw [LinearMap.trace_comp_comm', ← hcomm, ← LinearMap.comp_assoc, hpi]
  simp [FDRep.character]

@[simp]
theorem char_biprod (X Y : FDRep k G) : (X ⊞ Y).character = X.character + Y.character := by
  ext g
  have htot : (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom ∘ₗ (biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom
      + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom ∘ₗ (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom
      = LinearMap.id := by
    have h := congrArg (fun t : (X ⊞ Y) ⟶ (X ⊞ Y) => t.hom.hom.hom)
      (biprod.total (X := X) (Y := Y))
    simp only [Action.id_hom] at h
    exact h
  have hsplit : (X ⊞ Y).ρ g
      = ((X ⊞ Y).ρ g ∘ₗ (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom)
          ∘ₗ (biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom
        + ((X ⊞ Y).ρ g ∘ₗ (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom)
          ∘ₗ (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, htot,
      LinearMap.comp_id]
  rw [FDRep.character, hsplit, map_add,
    trace_comp_of_retraction biprod.inl biprod.fst biprod.inl_fst,
    trace_comp_of_retraction biprod.inr biprod.snd biprod.inr_snd, Pi.add_apply]

end Biproduct

section TensorUnit

open CategoryTheory MonoidalCategory

@[simp]
theorem char_tensorUnit (k : Type u) (G : Type v) [Field k] [Monoid G] :
    (𝟙_ (FDRep k G)).character = 1 := by
  ext g

  have hunit : 𝟙_ (FDRep k G) = FDRep.of (Representation.trivial k G k) := rfl
  rw [hunit, Pi.one_apply, character_of_trivial]

end TensorUnit

section Kernel

variable {k : Type u} {G : Type v} [Field k] [Group G]

@[simp]
theorem char_mul_of_mem_ker_left (V : FDRep k G) {g : G} (hg : g ∈ V.ρ.ker) (h : G) :
    V.character (g * h) = V.character h := by
  simp only [character, map_mul, MonoidHom.mem_ker.1 hg, one_mul]

end Kernel

section CommonKernel

variable {ι : Type*} {k : Type u} {G : Type v} [CommRing k] [Group G]

instance normal_iInf_ker (W : ι → FDRep k G) : (⨅ i, (W i).ρ.ker).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

end CommonKernel

end FDRep

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.GroupAlgebra.AssociatedModules
section





/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/AsModule.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



namespace DedekindZetaZeroFree.TauCeti

open CategoryTheory

open scoped MonoidAlgebra

@[simp]
theorem _root_.Representation.finrank_moduleCat_asModule
    {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    letI := ModuleCat.moduleOfAlgebraModule (k := k) (ModuleCat.of k[G] ρ.asModule)
    Module.finrank k (ModuleCat.of k[G] ρ.asModule) = Module.finrank k V := by
  let := ModuleCat.moduleOfAlgebraModule (k := k) (ModuleCat.of k[G] ρ.asModule)
  let e : (ModuleCat.of k[G] ρ.asModule) ≃ₗ[k] V :=
    { toFun := fun x ↦ ρ.asModuleEquiv x
      invFun := fun x ↦ ρ.asModuleEquiv.symm x
      left_inv := fun x ↦ by exact ρ.asModuleEquiv.toEquiv.left_inv x
      right_inv := fun x ↦ by exact ρ.asModuleEquiv.toEquiv.right_inv x
      map_add' := fun x y ↦ by exact ρ.asModuleEquiv.map_add x y
      map_smul' := fun r x ↦ by

        change ρ.asModuleEquiv (algebraMap k k[G] r • x) = r • ρ.asModuleEquiv x
        rw [Representation.asModuleEquiv_map_smul, ρ.asAlgebraHom.commutes]
        rfl }
  exact e.finrank_eq

namespace Representation

variable {k G V W : Type*} [CommSemiring k] [Monoid G]

variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

variable {ρ : _root_.Representation k G V} {σ : _root_.Representation k G W}

@[simp]
theorem _root_.Representation.asModuleEquiv_apply (x : ρ.asModule) :
    ρ.asModuleEquiv x = (x : V) :=
  (rfl)

@[simp]
theorem _root_.Representation.asModuleEquiv_symm_apply (x : V) :
    ρ.asModuleEquiv.symm x = x :=
  (rfl)

@[simp]
theorem _root_.Representation.IntertwiningMap.equivLinearMapAsModule_apply
    (f : _root_.Representation.IntertwiningMap ρ σ)
    (x : ρ.asModule) :
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f x = (f (x : V) : W) :=
  (rfl)

@[simp]
theorem _root_.Representation.IntertwiningMap.equivLinearMapAsModule_symm_apply
    (f : ρ.asModule →ₗ[k[G]] σ.asModule) (v : V) :
    ((_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm f) v =
      σ.asModuleEquiv (f (ρ.asModuleEquiv.symm v)) :=
  (rfl)

end Representation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.IntertwiningMaps
section





/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Intertwining.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



namespace ContRepresentation

section Intertwiners

universe u v w x y

variable {𝕜 : Type u} {G : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  {V : Type w} {W : Type x} {U : Type y}
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul 𝕜 W]
  [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousSMul 𝕜 U]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}
  {τ : ContRepresentation 𝕜 G U}

omit [CompleteSpace 𝕜] [T2Space V] [FiniteDimensional 𝕜 V] [ContinuousSMul 𝕜 V]
  [ContinuousSMul 𝕜 W] in

@[simp]
theorem _root_.ContIntertwiningMap.toIntertwiningMap_apply (f : ContIntertwiningMap π ρ) (v : V) :
    f.toIntertwiningMap v = f v :=
  (rfl)

end Intertwiners

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Continuous.SchurLemma
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Continuous/Schur.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace ContRepresentation

section Scalar

variable {𝕜 G V : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Monoid G]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul 𝕜 V] [FiniteDimensional 𝕜 V]

variable (π : ContRepresentation 𝕜 G V)

theorem exists_eq_smul_one_of_isIrreducible
    (hirr : Representation.IsIrreducible π.toRepresentation) (f : ContIntertwiningMap π π) :
    ∃ c : 𝕜, f = c • 1 := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := π.toRepresentation)).2 f.toIntertwiningMap
  refine ⟨c, ContIntertwiningMap.ext <| ContinuousLinearMap.ext fun v ↦ ?_⟩
  simpa [Algebra.algebraMap_eq_smul_one, ContIntertwiningMap.smul_apply,
    ContIntertwiningMap.one_apply] using congr($hc.symm v)

theorem eq_finrank_inv_mul_trace_smul_id_of_isIrreducible
    (hdim : (Module.finrank 𝕜 V : 𝕜) ≠ 0)
    (hirr : Representation.IsIrreducible π.toRepresentation) (f : ContIntertwiningMap π π) :
    f.toContinuousLinearMap
      = ((Module.finrank 𝕜 V : 𝕜)⁻¹ *
          LinearMap.trace 𝕜 V (f.toContinuousLinearMap : V →ₗ[𝕜] V)) •
        ContinuousLinearMap.id 𝕜 V := by
  obtain ⟨c, rfl⟩ := π.exists_eq_smul_one_of_isIrreducible hirr f
  ext v
  simp [mul_comm c, inv_mul_cancel_left₀ hdim]

end Scalar

end ContRepresentation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.TwoChartJetBounds
section








namespace DedekindZetaZeroFree.KPCplxPrincipalSeriesTransitionBounds
open Set
open scoped ContDiff

lemma compact_jet_bound (U K : Set ℂ) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (f : ℂ → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ D := by
  have hb (k : ℕ) : ∃ D : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ D := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k f) K := by
      apply ((hf.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hKU).congr
      intro x hx
      exact (iteratedFDerivWithin_of_isOpen k hU (hKU hx)).symm
    exact hK.exists_bound_of_continuousOn hc
  induction n with
  | zero =>
    obtain ⟨D, hD⟩ := hb 0
    exact ⟨max 1 D, le_max_left _ _, fun k hk x hx => by
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact (hD x hx).trans (le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨D, hD, hDb⟩ := ih
    obtain ⟨B, hB⟩ := hb (n+1)
    refine ⟨max D B, hD.trans (le_max_left _ _), fun k hk x hx => ?_⟩
    by_cases hn : k ≤ n
    · exact (hDb k hn x hx).trans (le_max_left _ _)
    · have : k = n+1 := by omega
      subst k
      exact (hB x hx).trans (le_max_right _ _)

private lemma weight_smooth (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => (Real.rpow ‖z‖ a : ℂ)) ({0}ᶜ : Set ℂ) := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz0
  exact (Complex.ofRealCLM.contDiff.comp_contDiffAt z
    (hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hz0))).contDiffWithinAt

lemma weighted_inversion_jet_bound (a : ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hKext : ∀ z ∈ K, 1 ≤ ‖z‖) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) H →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ n
        (fun x => (Real.rpow ‖x‖ a : ℂ) * H x⁻¹) z‖ ≤
        C * ∑ k ∈ Finset.range (n+1), KPCplxPrincipalSeriesJets.jetSup k H := by
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hKU : K ⊆ U := by
    intro z hz
    have h := hKext z hz
    change z ≠ 0
    intro he
    rw [he, norm_zero] at h
    linarith
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (Inv.inv : ℂ → ℂ) U := contDiffOn_inv ℝ
  have hw := weight_smooth a
  obtain ⟨D, hD, hDb⟩ := compact_jet_bound U K hU hK hKU _ hi n
  obtain ⟨B, hB, hBb⟩ := compact_jet_bound U K hU hK hKU _ hw n
  let C : ℝ := ∑ i ∈ Finset.range (n+1),
    (n.choose i : ℝ) * B * ((n-i).factorial : ℝ) * D ^ (n-i)
  refine ⟨max 1 C, le_max_left _ _, fun H hH z hz => ?_⟩
  let S : ℝ := ∑ k ∈ Finset.range (n+1), KPCplxPrincipalSeriesJets.jetSup k H
  have hS : 0 ≤ S := Finset.sum_nonneg fun k hk =>
    KPCplxPrincipalSeriesJets.jetNonneg k H hH
  have hzi : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_inv] using
      inv_le_one_of_one_le₀ (hKext z hz)
  have hc (m : ℕ) (hm : m ≤ n) :
      ‖iteratedFDeriv ℝ m (fun x : ℂ => H x⁻¹) z‖ ≤ (m.factorial : ℝ) * S * D ^ m := by
    have hb (k : ℕ) (hk : k ≤ m) :
        ‖iteratedFDerivWithin ℝ k H univ z⁻¹‖ ≤ S := by
      rw [iteratedFDerivWithin_univ]
      exact (KPCplxPrincipalSeriesJets.jetLe k H hH _ hzi).trans
        (Finset.single_le_sum (fun j hj => KPCplxPrincipalSeriesJets.jetNonneg j H hH)
          (Finset.mem_range.mpr (by omega)))
    have hd (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
        ‖iteratedFDerivWithin ℝ k (Inv.inv : ℂ → ℂ) U z‖ ≤ D ^ k := by
      rw [iteratedFDerivWithin_of_isOpen k hU (hKU hz)]
      exact (hDb k (hkm.trans hm) z hz).trans (le_self_pow₀ hD (by omega))
    have he := norm_iteratedFDerivWithin_comp_le hH.contDiffOn hi (by simp : (m : ℕ∞ω) ≤ (⊤ : ℕ∞))
      uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) (hKU hz) hb hd
    rw [iteratedFDerivWithin_of_isOpen m hU (hKU hz)] at he
    exact he
  have hmul := norm_iteratedFDerivWithin_mul_le hw
    (hH.comp_contDiffOn hi) hU.uniqueDiffOn (hKU hz) (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))
  simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_compl_singleton
    (show z ∈ ({0}ᶜ : Set ℂ) from hKU hz)] at hmul
  apply hmul.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * B * ((n-i).factorial * S * D ^ (n-i)) := by
      apply Finset.sum_le_sum
      intro i hi'
      have hin : i ≤ n := by simp only [Finset.mem_range] at hi'; omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hBb i hin z hz) (by positivity))
        (hc (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = C * S := by
      dsimp [C]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi'
      ring
    _ ≤ max 1 C * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS

lemma compatible_twoChart_jet_bound (a R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F H : ℂ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) H →
      (∀ z : ℂ, z ≠ 0 → F z = (Real.rpow ‖z‖ a : ℂ) * H z⁻¹) →
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖iteratedFDeriv ℝ n F z‖ ≤
        C * ∑ k ∈ Finset.range (n+1),
          (KPCplxPrincipalSeriesJets.jetSup k F + KPCplxPrincipalSeriesJets.jetSup k H) := by
  let K := Metric.closedBall (0 : ℂ) R \ Metric.ball (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hKext : ∀ z ∈ K, 1 ≤ ‖z‖ := by
    intro z hz
    exact le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hz.2)
  obtain ⟨C, hC, hCb⟩ := weighted_inversion_jet_bound a K hK hKext n
  refine ⟨C, hC, fun F H hF hH ht z hz => ?_⟩
  let S := ∑ k ∈ Finset.range (n+1),
    (KPCplxPrincipalSeriesJets.jetSup k F + KPCplxPrincipalSeriesJets.jetSup k H)
  have hnon (k : ℕ) : 0 ≤ KPCplxPrincipalSeriesJets.jetSup k F +
      KPCplxPrincipalSeriesJets.jetSup k H := add_nonneg
    (KPCplxPrincipalSeriesJets.jetNonneg k F hF) (KPCplxPrincipalSeriesJets.jetNonneg k H hH)
  have hS : 0 ≤ S := Finset.sum_nonneg fun k hk => hnon k
  by_cases hi : z ∈ Metric.ball (0 : ℂ) 1
  · have hb : ‖iteratedFDeriv ℝ n F z‖ ≤ S := by
      apply (KPCplxPrincipalSeriesJets.jetLe n F hF z (Metric.ball_subset_closedBall hi)).trans
      exact (le_add_of_nonneg_right (KPCplxPrincipalSeriesJets.jetNonneg n H hH)).trans
        (Finset.single_le_sum (fun k hk => hnon k) (Finset.mem_range.mpr (by omega)))
    exact hb.trans (le_mul_of_one_le_left hS hC)
  · have hzK : z ∈ K := ⟨hz, hi⟩
    have hz0 : z ≠ 0 := by
      intro he
      have hh := hKext z hzK
      rw [he, norm_zero] at hh
      linarith
    have he : F =ᶠ[nhds z] (fun x => (Real.rpow ‖x‖ a : ℂ) * H x⁻¹) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({0}ᶜ : Set ℂ) from hz0)]
        with x hx
      exact ht x hx
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    apply (hCb H hH z hzK).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Finset.sum_le_sum
    intro k hk
    exact le_add_of_nonneg_left (KPCplxPrincipalSeriesJets.jetNonneg k F hF)

lemma uniformCauchy_on_enlargedBall (a R : ℝ) (n : ℕ) (F H : ℕ → ℂ → ℂ)
    (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i))
    (hH : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (H i))
    (ht : ∀ i z, z ≠ 0 → F i z = (Real.rpow ‖z‖ a : ℂ) * H i z⁻¹)
    (hC : ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      ∑ k ∈ Finset.range (n+1),
        (KPCplxPrincipalSeriesJets.jetSup k (F i - F j) +
         KPCplxPrincipalSeriesJets.jetSup k (H i - H j)) < ε) :
    UniformCauchySeqOn (fun i => iteratedFDeriv ℝ n (F i)) Filter.atTop
      (Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨C, hC1, hb⟩ := compatible_twoChart_jet_bound a R n
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hCp : 0 < C := by linarith
  obtain ⟨N, hN⟩ := hC (ε / C) (div_pos hε hCp)
  refine ⟨N, fun i hi j hj z hz => ?_⟩
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply
    ((hF i).of_le (by simp)).contDiffAt ((hF j).of_le (by simp)).contDiffAt]
  have ht' : ∀ z : ℂ, z ≠ 0 → (F i - F j) z =
      (Real.rpow ‖z‖ a : ℂ) * (H i - H j) z⁻¹ := by
    intro z hz0
    simp only [Pi.sub_apply, ht i z hz0, ht j z hz0, mul_sub]
  exact (hb _ _ ((hF i).sub (hF j)) ((hH i).sub (hH j)) ht' z hz).trans_lt
    ((mul_lt_mul_of_pos_left (hN i hi j hj) hCp).trans_eq (mul_div_cancel₀ ε hCp.ne'))

end DedekindZetaZeroFree.KPCplxPrincipalSeriesTransitionBounds

end
