module

public import BitCMFinite
public import BitCMCompare
public import BitCMCartier

@[expose] public section

/-! Specialization of the degree-p map and compatibility with duplication. -/
noncomputable section
namespace BitCMOrbit
open Filter BitGenusCM BitCMReduce IsLocalRing Polynomial BitCMGenericMaps
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
variable {O : ValuationSubring ℂ} {a b s : ℂ} {a' b' r' : κ O}
variable {P Q : Polynomial O} {p : ℕ} [Fact p.Prime] [CharP (κ O) p]
variable [Infinite (κ O)]

theorem Sample.shape (sample : Sample a b s a' b' r' P Q)
    {s' : κ O} (ha : Red O a a') (hb : Red O b b') (hs : Red O s s')
    (rs : 3*r'^2+a' ≠ 0) (two : (2:κ O) ≠ 0) (three : (3:κ O) ≠ 0)
    (qn : Q.map (residue O) ≠ 0)
    (dp : (P.map (residue O)).natDegree ≤ p) (dq : (Q.map (residue O)).natDegree < p)
    (wr : derivative (P.map (residue O)) * Q.map (residue O) -
        P.map (residue O) * derivative (Q.map (residue O)) = 0)
    (nc : ∀ c : κ O, P.map (residue O) ≠ C c * Q.map (residue O)) :
    ∃ c q : κ O, c ≠ 0 ∧ q ≠ 0 ∧ P.map (residue O) = C (c*q) * Polynomial.X^p ∧
      Q.map (residue O) = C q ∧ a' = c^2*a'^p ∧ b' = c^3*b'^p ∧ 3*s'^2+a' ≠ 0 := by
  obtain ⟨l,n,ln,hP,hQ⟩ := BitCMCartier.affine _ _ qn dp dq wr nc
  let q := (Q.map (residue O)).coeff 0
  have hq : q ≠ 0 := fun h => qn (hQ.trans ((congrArg C h).trans (map_zero _)))
  let c := l/q
  let d := n/q
  have cn : c ≠ 0 := div_ne_zero ln hq
  have f : ∀ᶠ i in cofinite, ∀ x y, Red O x i → Rel P Q x y → Red O y (c*i^p+d) := by
    filter_upwards [specialize P qn] with i hi
    intro x y hx e
    have v := hi x y hx e
    rw [hP,hQ,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C] at v
    have eq : (l*i^p+n)/q = c*i^p+d := by unfold c d; ring
    rwa [eq] at v
  have gen := sample (fun i y => Red O y (c*i^p+d)) f
  obtain ⟨hd,ac,bc⟩ := BitCMCompare.compare two three a' b' c d cn (p:=p) (by
    filter_upwards [gen] with i hi
    obtain ⟨x,y,z,h,m,hx,hy,_,_⟩ := hi
    have dy := (((Red.four O).mul (((hx.pow 3).add (ha.mul hx)).add hb)).mul hy)
    rw [m.dbl] at dy
    exact dy.unique ((((hx.pow 2).sub ha).pow 2).sub (((Red.eight O).mul hb).mul hx)))
  have hh : n = 0 := (div_eq_zero_iff.mp hd).resolve_right hq
  refine ⟨c,q,cn,hq,?_,hQ,ac,bc,?_⟩
  · rw [hP,hh,map_zero,add_zero,show c*q=l from div_mul_cancel₀ _ hq]
  have inf : Tendsto (fun i : κ O => c*i^p+d) cofinite cofinite := by
    apply Function.Injective.tendsto_cofinite
    intro i j eq
    exact (frobenius_inj (κ O) p) (mul_left_cancel₀ cn (add_right_cancel eq))
  have skip := inf.eventually (eventually_cofinite_ne s')
  have move : Tendsto (J a' r') cofinite cofinite := shift r' _ rs
  obtain ⟨i,⟨x,y,z,h,m,hx,_,_,hh⟩,ne,ns⟩ := (gen.and (skip.and (move.eventually skip))).exists
  have r := (hh.sub hs).mul (hx.sub hs)
  rw [m.shift] at r
  rw [← r.unique (((Red.three O).mul (hs.pow 2)).add ha)]
  exact mul_ne_zero (sub_ne_zero.mpr ns) (sub_ne_zero.mpr ne)
end BitCMOrbit
set_option linter.hashCommand false in
#print axioms BitCMOrbit.Sample.shape
