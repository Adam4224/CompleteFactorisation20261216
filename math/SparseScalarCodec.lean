module

public import SparseFieldSeedSearch

@[expose] public section

/-! Astra 6.2. Canonical polynomial arithmetic for the exact solver field.
Binary tapes, reduced coefficients, and bounded modular powering use
the same scalar objects that occur in the verified solver. -/
noncomputable section
namespace SparseScalarCodec
open Polynomial SparseSolverField
open scoped BigOperators Polynomial

abbrev BPoly := (ZMod 2)[X]

variable {k : ℕ} (s : Seed k)

def fromBits (b : Seed.Bits k) : BPoly :=
  ∑ i : Fin k, monomial i.val (b i)

def toBits (p : BPoly) : Seed.Bits k := fun i => p.coeff i.val

noncomputable def rep (x : s.Scalar) : BPoly :=
  AdjoinRoot.modByMonicHom s.monic x

theorem toBits_rep (x : s.Scalar) : toBits (rep s x) = s.codec.symm x := by
  funext i
  change _ = s.basis.repr x i
  rw [Seed.basis, Module.Basis.repr_reindex]
  rw [Finsupp.equivMapDomain_apply]
  change _ = (AdjoinRoot.powerBasisAux' s.monic).repr x ((finCongr s.exactDegree).symm i)
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  rfl

theorem fromBits_coeff (b : Seed.Bits k) (i : Fin k) :
    (fromBits b).coeff i.val = b i := by
  rw [fromBits, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro j _ ne
    exact Finsupp.single_eq_of_ne' (fun h => ne (Fin.ext h))
  · simp

theorem fromBits_small (b : Seed.Bits k) : (fromBits b).degree < k := by
  simpa only [fromBits, ← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt b

theorem quotient_fromBits (b : Seed.Bits k) :
    AdjoinRoot.mk s.f (fromBits b) = s.codec b := by
  apply s.codec.symm.injective
  rw [Equiv.symm_apply_apply, ← toBits_rep]
  funext i
  change ((rep s (AdjoinRoot.mk s.f (fromBits b))).coeff i.val) = b i
  rw [rep, AdjoinRoot.modByMonicHom_mk]
  have fit : (fromBits b).degree<s.f.degree := by
    rw [degree_eq_natDegree s.monic.ne_zero,s.exactDegree]
    exact fromBits_small b
  rw [(modByMonic_eq_self_iff s.monic).mpr fit, fromBits_coeff]

theorem rep_degree (x : s.Scalar) : (rep s x).degree < k := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [rep, AdjoinRoot.modByMonicHom_mk]
  simpa only [degree_eq_natDegree s.monic.ne_zero, s.exactDegree] using
    degree_modByMonic_lt p s.monic

theorem roundtrip (x : s.Scalar) : fromBits (s.codec.symm x) = rep s x := by
  ext i
  by_cases small : i<k
  · rw [← toBits_rep]
    exact fromBits_coeff (toBits (rep s x)) ⟨i,small⟩
  · have room : k≤ i := Nat.le_of_not_lt small
    have left := coeff_eq_zero_of_degree_lt ((fromBits_small (s.codec.symm x)).trans_le
      (WithBot.coe_le_coe.mpr room))
    have right := coeff_eq_zero_of_degree_lt ((rep_degree s x).trans_le
      (WithBot.coe_le_coe.mpr room))
    exact left.trans right.symm

theorem reduce_quotient (p : BPoly) : AdjoinRoot.mk s.f (p %ₘ s.f)=AdjoinRoot.mk s.f p :=
  (AdjoinRoot.modByMonicHom_mk s.monic p).symm ▸
    AdjoinRoot.mk_leftInverse s.monic (AdjoinRoot.mk s.f p)

def addBits (a b : Seed.Bits k) : Seed.Bits k := fun i => a i + b i

theorem addBits_correct (a b : Seed.Bits k) :
    s.codec (addBits a b) = s.codec a + s.codec b :=
  s.basis.equivFun.symm.map_add a b

def mulBits (a b : Seed.Bits k) : Seed.Bits k :=
  toBits ((fromBits a * fromBits b) %ₘ s.f)

theorem mulBits_correct (a b : Seed.Bits k) :
    s.codec (mulBits s a b) = s.codec a * s.codec b := by
  apply s.codec.symm.injective
  rw [Equiv.symm_apply_apply, ← toBits_rep]
  unfold mulBits
  rw [← quotient_fromBits, ← quotient_fromBits, ← map_mul, rep, AdjoinRoot.modByMonicHom_mk]

def powInverse (f square : BPoly) : ℕ→BPoly
  | 0 => 1
  | i+1 => ((powInverse f square i)^2 * square) %ₘ f

theorem quotient_inverse_power (p : BPoly) (i : ℕ) :
    AdjoinRoot.mk s.f (powInverse s.f (p^2 %ₘ s.f) i)
    = (AdjoinRoot.mk s.f p)^(2^(i+1)-2) := by
  induction i with
  | zero => norm_num [powInverse]
  | succ i ih =>
      rw [powInverse, reduce_quotient, map_mul, map_pow, ih, reduce_quotient, map_pow]
      rw [← pow_mul, ← pow_add]
      congr 1
      rw [pow_succ 2 (i+1)]
      have pos : 1≤2^i := Nat.one_le_pow _ _ (by decide : 0<2)
      rw [pow_succ 2 i]
      omega

def invBits (a : Seed.Bits k) : Seed.Bits k :=
  let p := fromBits a
  if p = 0 then fun _ => 0 else
    toBits (powInverse s.f (p^2 %ₘ s.f) (k-1))

theorem invBits_correct (a : Seed.Bits k) (pos : 0<k) :
    s.codec (invBits s a) = (s.codec a)⁻¹ := by
  by_cases bz : fromBits a=0
  · have az : s.codec a=0 := by rw [← quotient_fromBits, bz, map_zero]
    simp only [invBits, if_pos bz, az, inv_zero]
    exact s.basis.equivFun.symm.map_zero
  · have az : s.codec a≠0 := by
      intro eq
      apply bz
      have h := roundtrip s (s.codec a)
      rw [Equiv.symm_apply_apply,eq,rep,map_zero] at h
      exact h
    have order : (s.codec a)^(2^k-1)=1 := by
      have h := FiniteField.pow_card_sub_one_eq_one (s.codec a) az
      rwa [Seed.cardinality] at h
    have aux : powInverse s.f (fromBits a ^ 2 %ₘ s.f) (k-1) =
        rep s (AdjoinRoot.mk s.f (powInverse s.f (fromBits a ^ 2 %ₘ s.f) (k-1))) := by
      cases k-1 with
      | zero =>
        rw [powInverse, rep, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff s.monic).mpr]
        rw [degree_one, degree_eq_natDegree s.monic.ne_zero, s.exactDegree]
        exact_mod_cast pos
      | succ i =>
        simp only [powInverse, rep, AdjoinRoot.modByMonicHom_mk]
        exact ((modByMonic_eq_self_iff s.monic).mpr (degree_modByMonic_lt _ s.monic)).symm
    have hit : AdjoinRoot.mk s.f (powInverse s.f (fromBits a ^ 2 %ₘ s.f) (k-1)) =
        (s.codec a)^(2^k-2) := by
      rw [quotient_inverse_power, quotient_fromBits, Nat.sub_add_cancel (by omega : 1≤k)]
    have p2 : 2≤2^k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [pow_succ]
      have one : 1≤2^j := Nat.one_le_pow _ _ (by decide : 0<2)
      omega
    have id : (s.codec a)^(2^k-2)=(s.codec a)⁻¹ := by
      calc
        (s.codec a)^(2^k-2) = ((s.codec a)^(2^k-2)*s.codec a)*(s.codec a)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ az, mul_one]
        _ = (s.codec a)⁻¹ := by
          rw [← pow_succ, show 2^k-2+1=2^k-1 by omega, order, one_mul]
    rw [invBits, if_neg bz, aux, toBits_rep, Equiv.apply_symm_apply, hit, id]

end SparseScalarCodec
#print axioms SparseScalarCodec.quotient_fromBits
#print axioms SparseScalarCodec.invBits_correct
