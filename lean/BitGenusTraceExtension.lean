module

public import BitGenusTracePowers

@[expose] public section

/-! Frobenius factors over arbitrary finite extensions. -/
noncomputable section
namespace BitGenusTraceDynamics
open LPPActualPicard LPPWeilBox Polynomial
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

private theorem mat_scalar (z : ℂ) : algebraMap ℂ Mat z = Matrix.scalar (Fin 4) z := rfl

private theorem det_eval (M : Mat) (a b c d : ℂ)
    (fac : ∀ z, M.charpoly.eval z = (z-a)*(z-b)*(z-c)*(z-d)) (P : ℂ[X]) (hp : P.Monic) :
    (aeval M P).det = P.eval a * P.eval b * P.eval c * P.eval d := by
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hp]
  generalize P.roots = S
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons z S ih =>
    have h : (aeval M (X - C z)).det = (z-a)*(z-b)*(z-c)*(z-d) := by
      rw [← fac,Matrix.eval_charpoly,map_sub,aeval_X,aeval_C,mat_scalar,
        ← neg_sub (Matrix.scalar (Fin 4) z) M,Matrix.det_neg,Fintype.card_fin]
      norm_num
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Matrix.det_mul,h,ih]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    ring

private theorem conj_factor {r q : ℝ} (hr : r^2 ≤ 4*q) :
    ∃ a : ℂ, a + conj a = (r:ℂ) ∧ Complex.normSq a = q := by
  let y := Real.sqrt (4*q-r^2)
  refine ⟨⟨r/2,y/2⟩,?_,?_⟩
  · rw [Complex.add_conj]; congr 1; change 2*(r/2) = r; ring
  · rw [Complex.normSq_apply]
    change r/2 * (r/2) + y/2 * (y/2) = _
    have hy : y^2 = 4*q-r^2 := Real.sq_sqrt (by linarith)
    nlinarith

private theorem quad (a z : ℂ) :
    (z-a)*(z-conj a) = z^2 - ((2*a.re:ℝ):ℂ)*z + (Complex.normSq a:ℂ) := by
  rw [← Complex.add_conj,← Complex.mul_conj]
  ring

private theorem power_bound (a : ℂ) (n : ℕ) :
    (2*(a^n).re)^2 ≤ 4 * Complex.normSq a ^ n := by
  rw [← map_pow,Complex.normSq_apply]
  nlinarith [sq_nonneg (a^n).im]

variable {p : ℕ} {a b : ℤ}

theorem stage_pow (R : Regular p a b) (I : Pairs p a b) {n : ℕ} (hn : 0 < n) :
    ∃ r s, Stage R I n ((p:ℝ)^n) r s := by
  obtain ⟨r,s,B,add,mul⟩ := roots R.large R.box
  obtain ⟨u,su,pu⟩ := conj_factor B.left
  obtain ⟨v,sv,pv⟩ := conj_factor B.right
  have f (z : ℂ) : (complexMatrix R I 1).charpoly.eval z =
      (z-u)*(z-conj u)*(z-v)*(z-conj v) := by
    rw [(start R I B add mul).2.2,Complex.ofReal_natCast,← su,← sv,← show u * conj u = (p:ℂ) by rw [Complex.mul_conj,pu,Complex.ofReal_natCast]]
    have e : v * conj v = u * conj u := by rw [Complex.mul_conj,Complex.mul_conj,pv,pu]
    linear_combination -(z^2 - (u + conj u)*z + u * conj u)*e
  have l := B.large
  refine ⟨2*(u^n).re,2*(v^n).re,hn,⟨l.trans (le_self_pow₀ (by linarith) hn.ne'),
    by simpa only [pu] using power_bound u n,by simpa only [pv] using power_bound v n⟩,fun z => ?_⟩
  have h := det_eval _ _ _ _ _ f (X^n - C z) (monic_X_pow_sub_C z hn.ne')
  simp only [map_sub,map_pow,aeval_X,aeval_C,mat_scalar,
    eval_sub,eval_pow,eval_X,eval_C,complexMatrix,pow_one] at h
  rw [Matrix.eval_charpoly,← neg_sub,Matrix.det_neg,Fintype.card_fin,complexMatrix,map_pow,h]
  have eu := quad (u^n) z
  have ev := quad (v^n) z
  rw [map_pow Complex.normSq,pu] at eu
  rw [map_pow Complex.normSq,pv] at ev
  rw [← eu,← ev,map_pow (starRingEnd ℂ),map_pow (starRingEnd ℂ)]
  ring

end BitGenusTraceDynamics
set_option linter.hashCommand false in
#print axioms BitGenusTraceDynamics.stage_pow
