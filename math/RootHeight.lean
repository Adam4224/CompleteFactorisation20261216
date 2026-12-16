module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. A public coefficient bound using the derivative-cleared target. -/
open Polynomial Finset
open scoped Classical
namespace RootHeight

/-- The coefficient sum below degree d, with explicit treatment of zero. -/
noncomputable def mass (p : ℂ[X]) (d : ℕ) := ∑ i ∈ range d, ‖p.coeff i‖

theorem mass_nonneg (p : ℂ[X]) (d : ℕ) : 0≤mass p d :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem sumBound (p : ℂ[X]) {d k : ℕ} (z : ℂ) {R : ℝ} (hR : 1≤R)
    (hz : ‖z‖≤R) (indices : ∀ i ∈ range d,i≤k) :
    ‖∑ i ∈ range d,p.coeff i*z^i‖ ≤ mass p d*R^k := by
  apply (norm_sum_le _ _).trans
  rw [mass,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hR (indices i hi))

theorem evalBound {p : ℂ[X]} {d : ℕ} (hd : p.natDegree<d) (z : ℂ) {R : ℝ}
    (hR : 1≤R) (hz : ‖z‖≤R) : ‖p.eval z‖ ≤ mass p d*R^d := by
  rw [eval_eq_sum_range' hd]
  exact sumBound p z hR hz (fun _ hi => (mem_range.mp hi).le)

/-- A Cauchy bound for each root of the public monic polynomial. -/
theorem rootRadius {g : ℂ[X]} (monic : g.Monic) {z : ℂ} (root : g.eval z=0) :
    ‖z‖ ≤ 1+mass g g.natDegree := by
  by_cases small : ‖z‖≤1
  · linarith [mass_nonneg g g.natDegree]
  have big : 1≤‖z‖ := le_of_not_ge small
  have nz : 0<‖z‖ := by linarith
  have pos : 0<g.natDegree := by
    by_contra hn
    have h := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hn)
    rw [h,eval_C] at root
    have hc : g.coeff 0=1 := by simpa only [Nat.eq_zero_of_not_pos hn] using monic.coeff_natDegree
    exact zero_ne_one (root.symm.trans hc)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eval_eq_sum_range,Finset.sum_range_succ,monic.coeff_natDegree,one_mul] at root
  have eq : z^g.natDegree= -(∑ i ∈ range g.natDegree,g.coeff i*z^i) := by linear_combination root
  have h := sumBound g z big (le_refl ‖z‖) (d:=g.natDegree) (k:=k)
    (fun i hi => by have := mem_range.mp hi; omega)
  have ne := congrArg norm eq
  rw [norm_pow,norm_neg,hk,pow_succ] at ne
  have q : ‖z‖^k * ‖z‖ ≤ mass g g.natDegree * ‖z‖^k := ne.le.trans (by simpa only [← hk] using h)
  have h' : ‖z‖≤mass g g.natDegree := le_of_mul_le_mul_right (by simpa only [mul_comm] using q) (pow_pos nz k)
  linarith

noncomputable def products (S : Finset ℂ) : ℂ[X] := ∏ z ∈ S,(X-C z)

theorem productHeight (S : Finset ℂ) {R : ℝ} (hR : 0≤R) (roots : ∀ z∈S, ‖z‖≤R) (i : ℕ) :
    ‖(products S).coeff i‖ ≤ (1+R)^S.card := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    simp only [products,prod_empty,card_empty,pow_zero,coeff_one]
    split_ifs <;> simp
  | @insert z S hz ih =>
    have hold (j : ℕ) := ih (fun r hr => roots r (mem_insert_of_mem hr)) j
    have hr := roots z (mem_insert_self z S)
    have hp : products (insert z S)=products S*(X-C z) := by
      rw [products,prod_insert hz,products,mul_comm]
    rw [hp,card_insert_of_notMem hz,pow_succ]
    cases i with
    | zero =>
      simp only [mul_sub,coeff_sub,coeff_mul_X_zero,zero_sub,coeff_mul_C,norm_neg,norm_mul]
      exact (mul_le_mul (hold 0) hr (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    | succ j =>
      rw [coeff_mul_X_sub_C]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      have hm := mul_le_mul (hold (j+1)) hr (norm_nonneg _) (by positivity)
      nlinarith [hold j]

theorem productsDegree (S : Finset ℂ) : (products S).natDegree=S.card := by
  classical
  unfold products
  rw [natDegree_prod _ _ (fun z _ => (monic_X_sub_C z).ne_zero)]
  simp [natDegree_X_sub_C]

theorem productsEval (S : Finset ℂ) (z : ℂ) : (products S).eval z = ∏ t ∈ S,(z-t) := by
  simp [products,eval_prod]

/-- Interpolating a derivative-cleared square cancels the root-separation
denominators. All factors in this coefficient estimate are public. -/
theorem clearedHeight (g p U : ℂ[X]) (S : Finset ℂ) (monic : g.Monic)
    (fac : g=products S) (_dimEq : g.natDegree=S.card) (pd : p.natDegree<S.card)
    (ud : U.natDegree<S.card) (divides : g ∣ p^2-(derivative g)^2*U) (i : ℕ) :
    let R := 1+mass g g.natDegree
    ‖p.coeff i‖ ≤ S.card*(1+mass U S.card*R^S.card)*(1+R)^S.card := by
  classical
  let R := 1+mass g g.natDegree
  let q (z : ℂ) := products (S.erase z)
  let w (z : ℂ) := p.eval z / (derivative g).eval z
  have oneR : 1≤R := by dsimp [R]; linarith [mass_nonneg g g.natDegree]
  have gf (z : ℂ) (hz : z∈S) : g=(X-C z)*q z := by
    rw [fac,products]
    exact (mul_prod_erase S (fun t => X-C t) hz).symm
  have root (z : ℂ) (hz : z∈S) : g.eval z=0 := by rw [gf z hz]; simp
  have radii (z : ℂ) (hz : z∈S) : ‖z‖≤R := rootRadius monic (root z hz)
  have der (z : ℂ) (hz : z∈S) : (derivative g).eval z=(q z).eval z := by
    rw [gf z hz,derivative_mul]; simp
  have dn (z : ℂ) (hz : z∈S) : (derivative g).eval z ≠ 0 := by
    rw [der z hz]
    change (products _).eval z≠0
    rw [productsEval]
    exact prod_ne_zero_iff.mpr (fun t ht => sub_ne_zero.mpr (mem_erase.mp ht).1.symm)
  have wb (z : ℂ) (hz : z∈S) : ‖w z‖ ≤ 1+mass U S.card*R^S.card := by
    have h := eval_eq_zero_of_dvd_of_eval_eq_zero divides (root z hz)
    simp only [eval_sub,eval_pow,eval_mul,sub_eq_zero] at h
    have sq : (w z)^2=U.eval z := by
      dsimp only [w]; rw [div_pow,h]; field_simp [dn z hz]
    have hn := congrArg norm sq
    rw [norm_pow] at hn
    have ub := evalBound ud z oneR (radii z hz)
    nlinarith [norm_nonneg (w z),sq_nonneg (‖w z‖-1)]
  have expansion : p=∑ z ∈ S,C (w z)*q z := by
    apply eq_of_degrees_lt_of_eval_finset_eq S
    · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr pd)
    · apply (degree_sum_le _ _).trans_lt
      rw [Nat.cast_withBot,Finset.sup_lt_iff (WithBot.bot_lt_coe S.card)]
      intro z hz
      apply (degree_le_natDegree).trans_lt
      apply WithBot.coe_lt_coe.mpr
      apply (natDegree_C_mul_le _ _).trans_lt
      change (products (S.erase z)).natDegree < _
      rw [productsDegree,card_erase_of_mem hz]
      exact Nat.pred_lt (card_ne_zero_of_mem hz)
    · intro z hz
      rw [Polynomial.eval_finsetSum,Finset.sum_eq_single z]
      · rw [eval_mul,eval_C,← der z hz]
        dsimp only [w]
        field_simp [dn z hz]
      · intro t _ htz
        rw [eval_mul]
        have hz' : z∈S.erase t := mem_erase.mpr ⟨htz.symm,hz⟩
        have val : (q t).eval z=0 := by
          change (products (S.erase t)).eval z=0
          rw [productsEval,prod_eq_zero_iff]
          exact ⟨z,hz',sub_self z⟩
        rw [val,mul_zero]
      · exact fun h => (h hz).elim
  rw [expansion,finsetSum_coeff]
  apply (norm_sum_le _ _).trans
  have eh (z : ℂ) (hz : z∈S) : ‖(C (w z)*q z).coeff i‖ ≤
      (1+mass U S.card*R^S.card)*(1+R)^S.card := by
    rw [coeff_C_mul,norm_mul]
    have qc := productHeight (S.erase z) (by linarith : 0≤R)
      (fun t ht => radii t (mem_of_mem_erase ht)) i
    have qp : (1+R)^(S.erase z).card≤(1+R)^S.card :=
      pow_le_pow_right₀ (by linarith) (Finset.card_le_card (erase_subset z S))
    have m0 := mass_nonneg U S.card
    exact mul_le_mul (wb z hz) (qc.trans qp) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ _z ∈ S,(1+mass U S.card*R^S.card)*(1+R)^S.card := sum_le_sum eh
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

noncomputable def zMass (p : ℤ[X]) (d : ℕ) : ℤ := ∑ i ∈ range d, |p.coeff i|

noncomputable def bound (g U : ℤ[X]) : ℤ :=
  let d := g.natDegree
  let R := 1+zMass g d
  (d:ℤ)*(1+zMass U d*R^d)*(1+R)^d

theorem mapMass (p : ℤ[X]) (d : ℕ) :
    mass (p.map (Int.castRingHom ℂ)) d=(zMass p d:ℝ) := by
  simp only [mass,zMass,coeff_map,eq_intCast,Complex.norm_intCast,Int.cast_sum,Int.cast_abs]

theorem integerHeight (g p U : ℤ[X]) (hg : g.Monic)
    (hir : Irreducible (g.map (Int.castRingHom (ZMod 2))))
    (pd : p.natDegree<g.natDegree) (ud : U.natDegree<g.natDegree)
    (divides : g ∣ p^2-(derivative g)^2*U) (i : ℕ) : |p.coeff i| ≤ bound g U := by
  classical
  let c := Int.castRingHom ℂ
  let G := g.map c
  let S := G.roots.toFinset
  have gm : G.Monic := hg.map _
  have iz : Irreducible g := Polynomial.Monic.irreducible_of_irreducible_map _ g hg hir
  have iq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg.isPrimitive).mp iz
  have sep : G.Separable := by
    have h := (PerfectField.separable_of_irreducible iq).map (f:=algebraMap ℚ ℂ)
    rw [Polynomial.map_map,RingHom.ext_int ((algebraMap ℚ ℂ).comp _) c] at h
    exact h
  have deg : G.natDegree=g.natDegree := hg.natDegree_map c
  have nroots : Multiset.card G.roots = G.natDegree := by
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  have sdeg : S.card=G.natDegree := (Multiset.toFinset_card_of_nodup (nodup_roots sep)).trans nroots
  have fac : G=products S := by
    change G=(G.roots.toFinset.val.map (fun z => X-C z)).prod
    rw [Multiset.toFinset_val,(nodup_roots sep).dedup]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq gm nroots).symm
  have rem : G ∣ (p.map c)^2-(derivative G)^2*(U.map c) := by
    simpa only [G,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,derivative_map] using Polynomial.map_dvd c divides
  have pd' : (p.map c).natDegree ≤ p.natDegree := natDegree_map_le
  have ud' : (U.map c).natDegree ≤ U.natDegree := natDegree_map_le
  have v := clearedHeight G (p.map c) (U.map c) S gm fac sdeg.symm
    (pd'.trans_lt (pd.trans_eq (sdeg.trans deg).symm))
    (ud'.trans_lt (ud.trans_eq (sdeg.trans deg).symm)) rem i
  simp only [sdeg,deg,G,c,mapMass,coeff_map,eq_intCast,Complex.norm_intCast] at v
  unfold bound
  exact_mod_cast v

#print axioms integerHeight
#print axioms clearedHeight
#print axioms rootRadius
#print axioms productHeight
end RootHeight
