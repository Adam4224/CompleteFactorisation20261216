module

public import BitCMShape
public import BitCMInvariant
public import BitCMSingular

@[expose] public section

/-! The squared Hasse coefficient of the reduced model and exclusion of
the nodal case using the half-period permutation at trace one. -/
noncomputable section
namespace BitCMTransfer
open Polynomial IsLocalRing BitGenusCM BitCMReduce BitCMOrbit
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem singular {k : Type} [Field k] (a b : k) (large : a ≠ 0 ∨ b ≠ 0)
    (two : (2:k) ≠ 0) (three : (3:k) ≠ 0) (zero : 4*a^3+27*b^2=0) :
    ∃ r : k, r ≠ 0 ∧ a = -3*r^2 ∧ b = 2*r^3 := by
  have four : (4:k) ≠ 0 := by rw [show (4:k)=2^2 by ring]; exact pow_ne_zero _ two
  have tn : (27:k) ≠ 0 := by rw [show (27:k)=3^3 by ring]; exact pow_ne_zero _ three
  have an : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_add] at zero
    exact mul_ne_zero tn (pow_ne_zero _ (large.resolve_left (not_ne_iff.mpr e))) zero
  have bn : b ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at zero
    exact mul_ne_zero four (pow_ne_zero _ an) zero
  refine ⟨-(3*b)/(2*a),div_ne_zero (neg_ne_zero.mpr (mul_ne_zero three bn))
    (mul_ne_zero two an),?_,?_⟩
  · field_simp
    linear_combination zero
  · field_simp
    linear_combination zero

variable {O : ValuationSubring ℂ} {a b β : O} {s : ℂ} {a' b' s' r' : κ O}
variable {p : ℕ} [Fact p.Prime] [CharP (κ O) p] [IsAlgClosed (κ O)]

theorem trace (p9 : 9 < p) (t : ℕ) (pos : 0 < t) (small : t^2 < p)
    (ha : Red O a a') (hb : Red O b b') (large : a' ≠ 0 ∨ b' ≠ 0)
    (hs : Red O s s') (sr : s^3+(a:ℂ)*s+(b:ℂ)=0) (rs : 3*r'^2+a' ≠ 0)
    (split : ∀ c : κ O, c^3+a'*c+b'=0 → ∃ x : ℂ, Red O x c ∧ x^3+(a:ℂ)*x+(b:ℂ)=0)
    (action : t=1 → 3*s'^2+a' ≠ 0 → 4*a'^3+27*b'^2 ≠ 0)
    (two : (2:κ O) ≠ 0) (three : (3:κ O) ≠ 0) (bt : Red O β (t:κ O))
    (P Q W : Polynomial O) (sample : Sample a b s a' b' r' P Q)
    (dp : (P.map (residue O)).natDegree ≤ p) (dq : (Q.map (residue O)).natDegree < p)
    (pr : P.map (residue O) ≠ 0 ∨ Q.map (residue O) ≠ 0)
    (wr : derivative P * Q - P * derivative Q = C (p : O)*W)
    (eq : C (β^2)*W^2*(Polynomial.X^3+C a*Polynomial.X+C b) =
      Q*(P^3+C a*P*Q^2+C b*Q^3)) :
    ∃ c : κ O, c ≠ 0 ∧ a' = c^2*a'^p ∧ b' = c^3*b'^p ∧ 4*a'^3+27*b'^2 ≠ 0 ∧
      (t:κ O)^2 = c * (((Polynomial.X^3+C a'*Polynomial.X+C b')^((p-1)/2) :
        Polynomial (κ O)).coeff (p-1))^2 := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have four : (4:κ O) ≠ 0 := by rw [show (4:κ O)=2^2 by ring]; exact pow_ne_zero _ two
  have qn := sample.finite ha.val hs.val pr
  have nc := sample.nonconstant ha hb hs sr large split three four qn
  have w := congrArg (Polynomial.map (residue O)) wr
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    ← derivative_map,← derivative_map,map_C,map_natCast,CharP.cast_eq_zero (κ O) p,
    map_zero,zero_mul] at w
  obtain ⟨c,q,cn,ne,hP,hQ,ac,bc,nz⟩ := sample.shape ha hb hs rs two three qn dp dq w nc
  have val := BitCMCartier.coeff (residue O) (by omega : 2 ≤ p) P Q W wr ne hQ
  have d := congrArg (Polynomial.map (residue O)) eq
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,map_C,map_X] at d
  rw [map_pow, (Red.ofO β).unique bt, (Red.ofO a).unique ha, (Red.ofO b).unique hb] at d
  have he := BitCMInvariant.compare odd a' b' c q (t:κ O) cn ne ac bc _ _ _ hP hQ val d
  refine ⟨c,cn,ac,bc,?_,he⟩
  intro e
  obtain ⟨r,rn,aa,bb⟩ := singular a' b' large two three e
  have one := BitCMSingular.trace_one p9 a' b' c r t pos small cn ac bc rn aa bb he
  exact action one nz e
end BitCMTransfer
set_option linter.hashCommand false in
#print axioms BitCMTransfer.trace
