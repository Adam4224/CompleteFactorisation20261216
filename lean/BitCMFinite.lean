module

public import BitCMSample
public import BitCMPrimitive
public import BitCMNode

@[expose] public section

/-! A generic scaled CM map has finite, nonconstant specialization. -/
noncomputable section
namespace BitCMOrbit
open Filter BitGenusCM BitCMReduce IsLocalRing Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {O : ValuationSubring ℂ} {a b s : ℂ} {a' b' r' : κ O}
variable {P Q : Polynomial O}

theorem Sample.finite [Infinite (κ O)] (sample : Sample a b s a' b' r' P Q)
    (ia : O.valuation a ≤ 1) (is' : O.valuation s ≤ 1)
    (prim : P.map (residue O) ≠ 0 ∨ Q.map (residue O) ≠ 0) :
    Q.map (residue O) ≠ 0 := by
  intro e
  have large : ∀ᶠ i in cofinite, ∀ x y, Red O x i → Rel P Q x y → 1 < O.valuation (y-s) := by
    filter_upwards [cofinite_ne (prim.resolve_right (not_ne_iff.mpr e))] with i hi
    intro x y hx h
    have hv := (hx.eval P).unit hi
    have q := hx.eval Q
    rw [e,eval_zero] at q
    rw [← show y*_ = _ from h,map_mul] at hv
    have big : 1 < O.valuation y := by
      by_contra! hy
      exact q.lt.not_ge (hv ▸ mul_le_of_le_one_left zero_le hy)
    rwa [O.valuation.map_sub_eq_of_lt_left (is'.trans_lt big)]
  obtain ⟨_,x,y,z,h,m,hx,_,_,hh⟩ := (sample (fun _ y => 1 < O.valuation (y-s)) large).exists
  have gt := hh.trans_le (le_mul_of_one_le_right zero_le hx.le)
  rw [← map_mul,m.shift] at gt
  have hn : Red O s (red O s) := ⟨is',rfl⟩
  exact gt.not_ge (((Red.three O).mul (hn.pow 2)).add (show Red O a _ from ⟨ia,rfl⟩)).val

theorem specialize (P : Polynomial O) (qn : Q.map (residue O) ≠ 0) :
    ∀ᶠ i in cofinite, ∀ x y, Red O x i → Rel P Q x y →
      Red O y ((P.map (residue O)).eval i / (Q.map (residue O)).eval i) := by
  filter_upwards [cofinite_ne qn] with i hi
  intro x y hx h
  have e := (hx.eval P).div (hx.eval Q) hi
  rw [← show y*_ = _ from h,mul_div_cancel_right₀ _ ((hx.eval Q).ne hi)] at e
  exact e

theorem constant_val (P : Polynomial O) (qn : Q.map (residue O) ≠ 0) (r : ℂ) :
    ∃ v : O.ValueGroup, ∀ᶠ i in cofinite, ∀ x y, Red O x i → Rel P Q x y →
      O.valuation (y-r) = v := by
  let F := P.map O.subtype - C r * Q.map O.subtype
  have e {x y : ℂ} (h : Rel P Q x y) : F.eval x = (y-r)*(Q.map O.subtype).eval x := by
    rw [show F = _ from rfl,eval_sub,eval_mul,eval_C,sub_mul]
    rw [show y*_ = _ from h]
  by_cases hf : F = 0
  · refine ⟨0, ?_⟩
    filter_upwards [cofinite_ne qn] with i hi
    intro x y hx h
    have l := e h
    rw [hf,eval_zero] at l
    rw [(mul_eq_zero.mp l.symm).resolve_right ((hx.eval Q).ne hi),map_zero]
  obtain ⟨t,U,V,tn,hu,hv,pr⟩ := BitCMPrimitive.primitive O 0 F hf
  have u : U = 0 := by
    apply Polynomial.map_injective O.subtype Subtype.val_injective
    rw [hu,mul_zero,Polynomial.map_zero]
  have vn : V.map (residue O) ≠ 0 := pr.resolve_left (by simp [u])
  refine ⟨(O.valuation t)⁻¹, ?_⟩
  filter_upwards [cofinite_ne qn,cofinite_ne vn] with i hi hj
  intro x y hx h
  have k := (hx.eval V).unit hj
  rw [hv,eval_mul,eval_C,e h,map_mul,map_mul,(hx.eval Q).unit hi,mul_one] at k
  exact eq_inv_of_mul_eq_one_right k

private theorem double_root {K : Type} [Field K] {a b s c : K} (four : (4:K) ≠ 0)
    (root : s^3+a*s+b=0)
    (dbl : 4*(c^3+a*c+b)*c = (c^2-a)^2-8*b*c)
    (fix : (c-s)*(c-s) = 3*s^2+a) :
    c^3+a*c+b=0 ∧ 3*c^2+a=0 := by
  have shifted : 4*(c^3+a*c+b)*(c-s) = ((c-s)^2-(3*s^2+a))^2 := by
    linear_combination dbl - (8*c + 4*s) * root
  rw [pow_two (c-s),fix,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at shifted
  have cub : c^3+a*c+b=0 := by
    rcases mul_eq_zero.mp shifted with h|h
    · exact (mul_eq_zero.mp h).resolve_left four
    · rwa [sub_eq_zero.mp h]
  refine ⟨cub,?_⟩
  apply sq_eq_zero_iff.mp
  linear_combination -dbl + 12*c*cub


theorem Sample.nonconstant [Infinite (κ O)] (sample : Sample a b s a' b' r' P Q)
    {s' : κ O} (ha : Red O a a') (hb : Red O b b') (hs : Red O s s')
    (sr : s^3+a*s+b=0) (large : a' ≠ 0 ∨ b' ≠ 0)
    (split : ∀ c : κ O, c^3+a'*c+b'=0 → ∃ x : ℂ, Red O x c ∧ x^3+a*x+b=0)
    (three : (3:κ O) ≠ 0) (four : (4:κ O) ≠ 0)
    (qn : Q.map (residue O) ≠ 0) :
    ∀ c : κ O, P.map (residue O) ≠ C c * Q.map (residue O) := by
  intro c bad
  have same : ∀ᶠ i in cofinite, ∀ x y, Red O x i → Rel P Q x y → Red O y c := by
    filter_upwards [specialize P qn, cofinite_ne qn] with i h hi
    intro x y hx e
    have k := h x y hx e
    rwa [bad,eval_mul,eval_C,mul_div_cancel_right₀ _ hi] at k
  have rc : c^3+a'*c+b'=0 ∧ 3*c^2+a'=0 := by
    obtain ⟨_,x,y,z,h,m,hx,hy,_,hh⟩ := (sample (fun _ y => Red O y c) same).exists
    have sr' := ((hs.pow 3).add (ha.mul hs)).add hb
    rw [sr] at sr'
    have dy := ((Red.four O).mul (((hx.pow 3).add (ha.mul hx)).add hb)).mul hy
    rw [m.dbl] at dy
    have hsh := (hh.sub hs).mul (hx.sub hs)
    rw [m.shift] at hsh
    exact double_root four (sr'.unique (Red.zero O))
      (dy.unique ((((hx.pow 2).sub ha).pow 2).sub (((Red.eight O).mul hb).mul hx)))
      (hsh.unique (((Red.three O).mul (hs.pow 2)).add ha))
  have cn : c ≠ 0 := by
    intro e
    simp [e] at rc
    exact large.elim (fun na => na rc.2) (fun nb => nb rc.1)
  obtain ⟨r,hr,rt⟩ := split c rc.1
  obtain ⟨v,ev⟩ := constant_val P qn r
  have both : ∀ᶠ i in cofinite, ∀ x y, Red O x i → Rel P Q x y →
      Red O y c ∧ O.valuation (y-r) = v := by
    filter_upwards [same,ev] with i hi hv
    exact fun x y hx e => ⟨hi x y hx e,hv x y hx e⟩
  obtain ⟨_,x,y,z,_,m,⟨hx,ex⟩,⟨_,ey⟩,⟨_,ez⟩,_⟩ :=
    (sample (fun _ y => Red O y c ∧ O.valuation (y-r) = v) both).exists
  obtain ⟨d,t⟩ := BitCMNode.shifted rt m.dbl m.sum m.prod
  have hn : x-r ≠ 0 := sub_ne_zero.mpr (fun eq => m.nz (eq.symm ▸ rt))
  have hv := hx.sub hr
  rw [sub_self] at hv
  exact BitCMNode.impossible ((Red.four O).unit four)
    (((Red.three O).mul hr).unit (mul_ne_zero three cn)) hv.lt hn
    (ey.trans ex.symm) (ez.trans ex.symm) d t

end BitCMOrbit
set_option linter.hashCommand false in
#print axioms BitCMOrbit.Sample.nonconstant
