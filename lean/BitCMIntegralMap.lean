module

public import BitCMSample
public import BitCMPrimitive
public import BitCMDivide
public import BitCMInvariant

@[expose] public section

/-! Clear denominators in the scaled differential equation over the valuation ring,
then divide the Wronskian by the residue characteristic before specializing. -/
noncomputable section
namespace BitCMTransfer
open Polynomial IsLocalRing BitGenusCM BitCMReduce
open scoped PeriodPair
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
variable {O : ValuationSubring ℂ} {p : ℕ}

theorem integral (L : PeriodPair) (u α : ℂ) (a b β : O) (hp : 0 < p)
    (unit : O.valuation (β:ℂ) = 1) (ab : α*(β:ℂ) = (p:ℂ))
    (P Q : Polynomial ℂ) (ne : Q ≠ 0) (dp : P.natDegree ≤ p) (dq : Q.natDegree < p)
    (rel : ∀ z : ℂ, z ∉ L.lattice → α*z ∉ L.lattice →
      u*℘[L] (α*z)*Q.eval (u*℘[L] z) = P.eval (u*℘[L] z))
    (eq : (derivative P * Q - P * derivative Q)^2 * (X^3+C (a:ℂ)*X+C (b:ℂ)) =
        C (α^2)*Q*(P^3+C (a:ℂ)*P*Q^2+C (b:ℂ)*Q^3)) :
    ∃ A B W : Polynomial O,
      (A.map (residue O)).natDegree ≤ p ∧ (B.map (residue O)).natDegree < p ∧
      (A.map (residue O) ≠ 0 ∨ B.map (residue O) ≠ 0) ∧
      (∀ z : ℂ, z ∉ L.lattice → α*z ∉ L.lattice →
        BitCMOrbit.Rel A B (u*℘[L] z) (u*℘[L] (α*z))) ∧
      derivative A * B - A * derivative B = C (p:O)*W ∧
      C (β^2)*W^2*(X^3+C a*X+C b) = B*(A^3+C a*A*B^2+C b*B^3) := by
  obtain ⟨t,A,B,tn,hA,hB,pr⟩ := BitCMPrimitive.primitive O P Q ne
  have g : ((X^3+C a*X+C b : Polynomial O).map (residue O)) ≠ 0 := by
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C] using
      BitCMInvariant.monic (residue O a) (residue O b)
  have wr : C (β^2)*(derivative A*B-A*derivative B)^2*(X^3+C a*X+C b) =
      C ((p:O)^2)*(B*(A^3+C a*A*B^2+C b*B^3)) := by
    apply Polynomial.map_injective O.subtype Subtype.val_injective
    simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,map_X,
      map_C,← derivative_map,hA,hB,derivative_C_mul]
    rw [map_pow O.subtype,map_pow O.subtype,map_natCast O.subtype,← ab,
      map_pow C,map_pow C,map_mul C]
    rw [map_pow C] at eq
    rw [show O.subtype a = (a:ℂ) from rfl,show O.subtype b = (b:ℂ) from rfl,
      show O.subtype β = (β:ℂ) from rfl]
    linear_combination (C (β:ℂ)^2*C t^4)*eq
  obtain ⟨W,hW,hD⟩ := BitCMDivide.divide p hp β unit _ _ _ g wr
  refine ⟨A,B,W,?_,?_,pr,?_,hW,hD⟩
  · refine (natDegree_map_le).trans ?_
    rw [← natDegree_map_eq_of_injective (f := O.subtype) Subtype.val_injective, hA,
      natDegree_C_mul tn]
    exact dp
  · refine (natDegree_map_le).trans_lt ?_
    rw [← natDegree_map_eq_of_injective (f := O.subtype) Subtype.val_injective, hB,
      natDegree_C_mul tn]
    exact dq
  · intro z hz hn
    unfold BitCMOrbit.Rel
    rw [hA,hB,eval_mul,eval_mul,eval_C,← rel z hz hn]
    ring
end BitCMTransfer
set_option linter.hashCommand false in
#print axioms BitCMTransfer.integral
