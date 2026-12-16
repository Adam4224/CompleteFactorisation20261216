module

public import NativeProbeParameters

@[expose] public section

/-! Astra 6.2. Compute the monic polynomial's discriminant from its integer
remainder matrix, and the exact printed ceiling by an integer square root. -/
noncomputable section
namespace NativeProbeOrderDiscriminant

open NativeInitializedField NativeProbeParameters Polynomial Matrix
open scoped NumberField Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def derivativeMatrix (g : ℤ[X]) : Matrix (Fin g.natDegree) (Fin g.natDegree) ℤ :=
  fun i j => (((derivative g)*X^j.val) %ₘ g).coeff i.val

def discriminantInteger (g : ℤ[X]) : ℤ :=
  (-1)^(g.natDegree*(g.natDegree-1)/2)*(derivativeMatrix g).det

private theorem norm_matrix {N n : ℕ} (P : Proposal N n) :
    Algebra.norm ℚ (algebraMap (𝓞 P.K) P.K (aeval P.beta (derivative P.g))) =
      ((derivativeMatrix P.g).det : ℚ) := by
  let g := P.g
  let c := Int.castRingHom ℚ
  let q := g.map c
  let hm : g.Monic := P.input.monic
  let hq : q.Monic := hm.map c
  let pb := AdjoinRoot.powerBasis' hq
  let e : Fin pb.dim ≃ Fin g.natDegree :=
    finCongr (show pb.dim = g.natDegree from hm.natDegree_map c)
  let b := pb.basis.reindex e
  let z := AdjoinRoot.mk q ((derivative g).map c)
  have value : algebraMap (𝓞 P.K) P.K (aeval P.beta (derivative P.g)) = z := by
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap ℚ]
    change aeval (AdjoinRoot.root q) ((derivative g).map c) = z
    exact AdjoinRoot.aeval_eq (f:=q) _
  have meq : Algebra.leftMulMatrix b z = (derivativeMatrix g).map c := by
    ext i j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    dsimp only [b]
    rw [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
    change pb.basis.repr (z * pb.basis (e.symm j)) (e.symm i) = _
    have hpow : pb.basis (e.symm j) = (AdjoinRoot.root q)^j.val := by
      rw [pb.basis_eq_pow]
      rfl
    rw [hpow]
    have prod : z*(AdjoinRoot.root q)^j.val = AdjoinRoot.mk q (((derivative g)*X^j.val).map c) := by
      simp only [z,Polynomial.map_mul,Polynomial.map_pow,map_X,_root_.map_mul,map_pow,AdjoinRoot.mk_X]
    rw [prod]
    have hi : i.val < q.natDegree := by
      rw [show q.natDegree = g.natDegree from hm.natDegree_map c]
      exact i.isLt
    refine (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hq
      (AdjoinRoot.mk q (((derivative g)*X^j.val).map c)) ⟨i.val, hi⟩).trans ?_
    rw [AdjoinRoot.modByMonicHom_mk]
    dsimp only [q]
    rw [← map_modByMonic c hm,coeff_map] <;> rfl
  rw [value]
  refine (Algebra.norm_eq_matrix_det b z).trans ?_
  rw [meq]
  change _ = c (derivativeMatrix g).det
  rw [RingHom.map_det]
  rfl

theorem matches_integer {N n : ℕ} (P : Proposal N n) :
    ProbeGlobalDiscriminant.orderDiscriminant P.beta = discriminantInteger P.g := by
  rw [ProbePolynomialDiscriminant.order_discr_eq_signed_derivative_norm
    P.beta P.input.generator P.g P.minpoly_beta]
  have degree : P.g.natDegree = Module.finrank ℚ P.K :=
    (NativeAdjoinedField.sameDegree _).trans (P.degree.trans (NativePrintedProbeBook.degreeK P).symm)
  have sign : (-1:ℤ)^(P.g.natDegree*(P.g.natDegree-1)/2) =
      (-1:ℤ)^(Module.finrank ℚ P.K*(Module.finrank ℚ P.K-1)/2) := by rw [degree]
  unfold discriminantInteger
  rw [sign]
  congr 1
  have h := norm_matrix P
  rw [← Algebra.coe_norm_int] at h
  exact (Int.cast_injective (α:=ℚ)) h

def ceilingSqrt (m : ℕ) : ℕ := if m=0 then 0 else (m-1).sqrt+1

theorem ceilingSqrt_eq (m : ℕ) : ⌈Real.sqrt (m : ℝ)⌉₊ = ceilingSqrt m := by
  by_cases z : m=0
  · subst m
    simp [ceilingSqrt]
  rw [ceilingSqrt,if_neg z,Nat.ceil_eq_iff (by omega : (m-1).sqrt+1 ≠ 0)]
  rw [Nat.add_sub_cancel]
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    have h := Nat.sqrt_le' (m-1)
    exact_mod_cast (h.trans_lt (by omega : m-1 < m))
  · apply (Real.sqrt_le_left (by positivity)).mpr
    have h := Nat.lt_succ_sqrt' (m-1)
    rw [Nat.succ_eq_add_one] at h
    exact_mod_cast (show m ≤ ((m-1).sqrt+1)^2 by omega)

theorem exact_ceiling {N n : ℕ} (P : Proposal N n) : X0 P = ceilingSqrt (G P) := by
  unfold X0 G
  simpa only [Nat.cast_natAbs, Int.cast_abs] using
    ceilingSqrt_eq (ProbeGlobalDiscriminant.orderDiscriminant P.beta).natAbs

theorem G_integer {N n : ℕ} (P : Proposal N n) :
    G P = (discriminantInteger P.g).natAbs := by rw [G,matches_integer]

end NativeProbeOrderDiscriminant
