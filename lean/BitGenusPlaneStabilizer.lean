module

public import BitGenusPlaneDiagonal
public import BitGenusPlaneParity
public import Batteries.Tactic.OpenPrivate
import all CantorRawQuinticMass
import all LPPPicardQuintics

@[expose] public section

/-! Astra 6.2. In odd trace, a reduced marked stabilizer forces a diagonal quintic. -/
noncomputable section
open scoped Polynomial BigOperators
namespace BitGenusPlaneStabilizer
open Polynomial CantorPointCountField CantorRawQuinticOrbit CantorRawQuinticMass
open CantorPointCountFibres CantorRawQuinticFibre
open BitGenusPlaneDiagonal (diagonal)
open private transformedRootOfFix from CantorRawQuinticMass
open private cardAny from LPPPicardQuintics
set_option maxHeartbeats 800000

variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)]

abbrev orders (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] := BitGenusPlaneDiagonal.orders p

theorem orders_card (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] :
    (orders p).card ≤ 10 := BitGenusPlaneDiagonal.orders_card p

private theorem coeff_scale {K : Type*} [Field K] (f : K[X]) (u : K) (i : ℕ) :
    (f.comp (C u * X)).coeff i = f.coeff i * u^i := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro f g hf hg
    simp [add_comp, coeff_add, hf, hg, add_mul]
  · intro n a
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
      ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
    by_cases h : n=i <;> simp [coeff_monomial,h]

private theorem scalar_relation {K : Type*} [Field K] {g : K[X]}
    (m : Stabilizer g) (offset : m.1.2.2 = 0) {n : ℕ} (hc : g.coeff n ≠ 0) :
    (m.1.1:K)^2 * (m.1.2.1:K)^n = 1 := by
  have h := congrArg (fun f : K[X] => f.coeff n) m.2
  simp only [transform, linear, offset, map_zero, add_zero, coeff_C_mul, coeff_scale] at h
  apply mul_right_cancel₀ hc
  linear_combination h

private theorem slope_power {K : Type*} [Field K] {g : K[X]} (dg : g.natDegree=5)
    (m : Stabilizer g) (offset : m.1.2.2 = 0) {n : ℕ} (hc : g.coeff n ≠ 0) :
    m.1.2.1 ^ (5-n) = 1 := by
  have hn : n ≤ 5 := by
    by_contra! h
    exact hc (coeff_eq_zero_of_natDegree_lt (by omega))
  have htop : g.coeff 5 ≠ 0 := by
    rw [← dg, coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro e
    simp [e] at dg
  have reln := scalar_relation m offset hc
  have rel5 := scalar_relation m offset htop
  have eqpow : (m.1.2.1:K)^5 = (m.1.2.1:K)^n :=
    mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) (rel5.trans reln.symm)
  apply Units.ext
  change (m.1.2.1:K)^(5-n)=1
  apply mul_right_cancel₀ (pow_ne_zero n (Units.ne_zero m.1.2.1))
  rw [← pow_add, Nat.sub_add_cancel hn, one_mul, eqpow]

private theorem no_odd_case {g : (Base p)[X]} (two : (2:Base p) ≠ 0)
    (dg : g.natDegree = 5) (odd : Odd (projectiveCountOne g))
    (m : Stabilizer g) (off : m.1.2.2 = 0) (neq : m.1.2.1 ≠ 1) (h0 : g.coeff 0 = 0)
    (h1 : g.coeff 1 ≠ 0) : False := by
  let u := m.1.2.1
  have u4 : u^4 = 1 := slope_power dg m off h1
  have vanish (n : ℕ) (even : Even n) : g.coeff n = 0 := by
    by_cases hn : n ≤ 5
    · have cases : n=0 ∨ n=2 ∨ n=4 := by obtain ⟨x,hx⟩ := even; omega
      rcases cases with rfl | rfl | rfl
      · exact h0
      · by_contra h2
        have u3 : u^3 = 1 := slope_power dg m off h2
        have e : u^4 = u := by rw [show 4=3+1 by decide, pow_add, u3, pow_one, one_mul]
        exact neq (e.symm.trans u4)
      · by_contra h4
        exact neq (by simpa using slope_power dg m off h4)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have poly : g.comp (C (-1:Base p)*X) = -g := by
    ext n
    rw [coeff_scale, coeff_neg]
    rcases Nat.even_or_odd n with ev | od
    · rw [vanish n ev, zero_mul, neg_zero]
    · rw [od.neg_one_pow, mul_neg_one]
  have oddEval (x : Base p) : g.eval (-x) = -g.eval x := by
    simpa [eval_comp] using congrArg (fun f : (Base p)[X] => f.eval x) poly
  exact (Nat.not_even_iff_odd.mpr odd) (BitGenusPlaneParity.even_projective g two oddEval)

private theorem diagonal_case {K : Type*} [Field K] {g : K[X]} (dg : g.natDegree=5)
    (m : Stabilizer g) (off : m.1.2.2=0) (neq : m.1.2.1≠1) (h0 : g.coeff 0≠0) :
    g = C (g.coeff 5) * X^5 + C (g.coeff 0) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ord : orderOf m.1.2.1 = 5 := orderOf_eq_prime (slope_power dg m off h0) neq
  ext n
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  by_cases h5 : n=5
  · subst n
    simp
  · by_cases hzero : n=0
    · subst n
      simp
    · have hc : g.coeff n=0 := by
        by_cases hn : n≤5
        · by_contra h
          have hd := orderOf_dvd_of_pow_eq_one (slope_power dg m off h)
          rw [ord] at hd
          omega
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h5,hzero,hc]

private theorem exceptional {f : (Base p)[X]} (large : 8100 ≤ p) (sf : Squarefree f)
    (df : f.natDegree = 5) (odd : Odd (projectiveCountOne f))
    (m : Stabilizer f) (neq : m.1.2.1 ≠ 1) : GuardedCantorPopulation.orderOf f ∈ orders p := by
  let u : Base p := m.1.2.1
  let c : Base p := m.1.2.2/(1-u)
  let t : Move (Base p) := (1,1,c)
  let d : Move (Base p) := (m.1.1,m.1.2.1,0)
  let g := transform t f
  have un : 1-u ≠ 0 := fun e => neq (Units.ext (sub_eq_zero.mp e).symm)
  have cfix : u*c+m.1.2.2=c := by
    dsimp [c]
    field_simp [un]
    ring
  have comm : compose m.1 t = compose t d := by
    simp [compose,t,d,u,cfix]
  have fix : transform d g = g := by
    change transform d (transform t f) = transform t f
    rw [transformCompose, ← comm, ← transformCompose,m.2]
  let m' : Stabilizer g := ⟨d,fix⟩
  have dg := (degree t f).trans df
  have gs := squarefree t sf
  have go : Odd (projectiveCountOne g) := by
    rw [(sameCounts t f).1]
    exact odd
  by_cases h0 : g.coeff 0 = 0
  · have h1 : g.coeff 1 ≠ 0 := by
      intro z
      have div : (X : (Base p)[X])^2 ∣ g := X_pow_dvd_iff.mpr (fun i hi => by
        have h : i=0 ∨ i=1 := by omega
        rcases h with rfl | rfl <;> assumption)
      exact not_isUnit_X (gs X (by simpa [pow_two] using div))
    exact False.elim (no_odd_case (LPPGeometryTransfer.two_ne large) dg go m' rfl neq h0 h1)
  · have hdiag : g = diagonal (g.coeff 5) (g.coeff 0) := diagonal_case dg m' rfl neq h0
    have h5 : g.coeff 5 ≠ 0 := by
      rw [← dg,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr gs.ne_zero
    have ord := BitGenusPlaneDiagonal.diagonal_mem large h5 h0 (hdiag ▸ gs) (hdiag ▸ dg)
    have each : f ∈ orderFibre p (GuardedCantorPopulation.orderOf f) :=
      memOrderFibre.mpr ⟨df,sf,rfl⟩
    have go' : g ∈ orbit f := memOrbit.mpr ⟨t,rfl⟩
    have e := (memOrderFibre.mp (byOrbit (LPPGeometryTransfer.two_ne large) each go')).2.2
    rwa [← hdiag,e] at ord

private theorem translation_zero {f : (Base p)[X]} (big : 8100 ≤ p) (sf : Squarefree f)
    (df : f.natDegree=5) (m : Stabilizer f) (one : m.1.2.1=1) : m.1.2.2=0 := by
  classical
  let E := AlgebraicClosure (Base p)
  letI : DecidableEq E := Classical.decEq E
  let i : Base p →+* E := algebraMap _ _
  let R : Finset E := ((f.map i).roots).toFinset
  have split : (f.map i).Splits := IsAlgClosed.splits _
  have sep : f.Separable := PerfectField.separable_iff_squarefree.mpr sf
  have rc : R.card=5 := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep.map), ← split.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective i.injective, df]
  have nz : f.map i ≠ 0 := map_ne_zero sf.ne_zero
  let shift : E → E := fun x => x+i m.1.2.2
  have inj : Function.Injective shift := fun _ _ h => add_right_cancel h
  have incl : R.image shift ⊆ R := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have yr := (mem_roots nz).mp (Multiset.mem_toFinset.mp hy)
    have res := transformedRootOfFix i m yr
    apply Multiset.mem_toFinset.mpr ((mem_roots nz).mpr _)
    simpa [shift,one] using res
  have eq : R.image shift = R := Finset.eq_of_subset_of_card_le incl
    (by rw [Finset.card_image_of_injective _ inj])
  have e : (∑ x ∈ R,x) = (∑ x ∈ R,x)+5*i m.1.2.2 := by
    calc
      _ = ∑ x ∈ R.image shift,x := by rw [eq]
      _ = ∑ x ∈ R,shift x := Finset.sum_image (fun a _ b _ h => inj h)
      _ = _ := by simp [shift,Finset.sum_add_distrib,rc,nsmul_eq_mul]
  have hz : (5:E)*i m.1.2.2=0 := by linear_combination -e
  have five : (5:Base p)≠0 := by
    intro z
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp (by exact_mod_cast z)
    have hb := Nat.le_of_dvd (by decide : 0<5) hd
    omega
  apply i.injective
  rw [map_zero]
  have fiveE : (5 : E) ≠ 0 := by
    intro zero
    apply five
    apply i.injective
    rwa [map_ofNat, map_zero]
  exact (mul_eq_zero.mp hz).resolve_left fiveE

private theorem stabilizerCard (f : (Base p)[X]) : Nat.card (Stabilizer f) = stabilizerSize f := by
  unfold stabilizerSize
  apply cardAny

theorem stabilizer_le_two {f : (Base p)[X]} (large : 8100 ≤ p) (sf : Squarefree f)
    (df : f.natDegree=5) (odd : Odd (projectiveCountOne f))
    (exclude : GuardedCantorPopulation.orderOf f ∉ orders p) : stabilizerSize f ≤ 2 := by
  classical
  have slope (m : Stabilizer f) : m.1.2.1=1 := by
    by_contra h
    exact exclude (exceptional large sf df odd m h)
  have off (m : Stabilizer f) : m.1.2.2=0 := translation_zero large sf df m (slope m)
  have sign (m : Stabilizer f) : (m.1.1:Base p) = 1 ∨ (m.1.1:Base p) = -1 := by
    have hn : f.coeff 5 ≠ 0 := by
      rw [← df,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr sf.ne_zero
    have h : (m.1.1:Base p)^2=1 := by simpa [slope m] using scalar_relation m (off m) hn
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)
  let key (m : Stabilizer f) : Bool := decide ((m.1.1:Base p) = 1)
  have inj : Function.Injective key := by
    intro m n h
    have signEq : m.1.1 = n.1.1 := by
      apply Units.ext
      have hpred : ((m.1.1:Base p)=1) ↔ ((n.1.1:Base p)=1) := by
        change decide ((m.1.1:Base p)=1) = decide ((n.1.1:Base p)=1) at h
        exact decide_eq_decide.mp h
      by_cases hm : (m.1.1:Base p)=1
      · exact hm.trans (hpred.mp hm).symm
      · have hn : (n.1.1:Base p)≠1 := fun e => hm (hpred.mpr e)
        exact ((sign m).resolve_left hm).trans ((sign n).resolve_left hn).symm
    exact Subtype.ext (Prod.ext signEq (Prod.ext ((slope m).trans (slope n).symm)
      ((off m).trans (off n).symm)))
  have hcard : Nat.card (Stabilizer f) ≤ Nat.card Bool :=
    Nat.card_le_card_of_injective key inj
  have hbool : Nat.card Bool = 2 :=
    Nat.card_eq_fintype_card.trans (by decide : Fintype.card Bool = 2)
  rw [← stabilizerCard]
  exact hcard.trans_eq hbool

end BitGenusPlaneStabilizer

set_option linter.hashCommand false in
#print axioms BitGenusPlaneStabilizer.orders_card

set_option linter.hashCommand false in
#print axioms BitGenusPlaneStabilizer.stabilizer_le_two
