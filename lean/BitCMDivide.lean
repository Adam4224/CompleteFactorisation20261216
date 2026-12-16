module

public import BitCMPrimitive

@[expose] public section

/-! A primitive factor detects integrality after squaring. This permits
division of the Wronskian by p before reduction. -/
noncomputable section
namespace BitCMDivide
open Polynomial IsLocalRing BitCMReduce
set_option maxHeartbeats 1000000

theorem integral {O : ValuationSubring ℂ} (β : O) (unit : O.valuation (β:ℂ) = 1)
    (F : Polynomial ℂ) (G H : Polynomial O) (pr : G.map (residue O) ≠ 0)
    (h : C (O.subtype β ^ 2) * F^2 * G.map O.subtype = H.map O.subtype) :
    ∃ W : Polynomial O, W.map O.subtype = F := by
  by_cases hf : F = 0
  · exact ⟨0, by rw [hf, Polynomial.map_zero]⟩
  obtain ⟨s,A,B,sn,hA,hB,prim⟩ := BitCMPrimitive.primitive O 0 F hf
  have az : A = 0 := by
    apply Polynomial.map_injective O.subtype Subtype.val_injective
    rw [hA, mul_zero, Polynomial.map_zero]
  have bn : B.map (residue O) ≠ 0 := prim.resolve_left (by simp [az])
  have good : 1 ≤ O.valuation s := by
    by_contra! lt
    let d : O := ⟨s,(O.valuation_le_one_iff _).mp lt.le⟩
    have dz : residue O d = 0 := (Red.ofO d).unique (Red.of_lt lt)
    have nz : residue O β ≠ 0 := by
      intro eq
      have bad := Red.ofO β
      rw [eq] at bad
      exact bad.lt.ne unit
    have eq : C (β^2) * B^2 * G = C (d^2) * H := by
      apply Polynomial.map_injective O.subtype Subtype.val_injective
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_pow, hB,
        show O.subtype d = s from rfl, ← h]
      ring
    have red := congrArg (Polynomial.map (residue O)) eq
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_pow, dz,
      zero_pow (by decide : 2 ≠ 0), map_zero, zero_mul] at red
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (C_ne_zero.mpr nz))
      (pow_ne_zero 2 bn)) pr red
  have iv : O.valuation s⁻¹ ≤ 1 := by
    calc
      _ ≤ O.valuation s⁻¹ * O.valuation s := le_mul_of_one_le_right zero_le good
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ sn, map_one]
  let d : O := ⟨s⁻¹,(O.valuation_le_one_iff _).mp iv⟩
  refine ⟨C d * B, ?_⟩
  rw [Polynomial.map_mul, map_C, hB, ← mul_assoc, ← map_mul,
    show O.subtype d = s⁻¹ from rfl, inv_mul_cancel₀ sn, map_one, one_mul]

theorem divide {O : ValuationSubring ℂ} (p : ℕ) (hp : 0 < p) (β : O)
    (unit : O.valuation (β:ℂ) = 1) (U G H : Polynomial O)
    (pr : G.map (IsLocalRing.residue O) ≠ 0)
    (h : C (β^2) * U^2 * G = C ((p:O)^2) * H) :
    ∃ W : Polynomial O, U = C (p:O)*W ∧ C (β^2)*W^2*G = H := by
  have pn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let F := C (p:ℂ)⁻¹ * U.map O.subtype
  have prod : C (p:ℂ) * F = U.map O.subtype := by
    unfold F
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ pn, map_one, one_mul]
  have eq : C (O.subtype β ^ 2) * F^2 * G.map O.subtype = H.map O.subtype := by
    have mapped := congrArg (Polynomial.map O.subtype) h
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C] at mapped
    rw [map_pow O.subtype, map_pow O.subtype, map_natCast O.subtype, ← prod] at mapped
    apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 pn))
    rw [← mapped, map_pow, map_pow]
    ring
  obtain ⟨W, hw⟩ := integral β unit F G H pr eq
  refine ⟨W, ?_, ?_⟩
  · apply Polynomial.map_injective O.subtype Subtype.val_injective
    rw [Polynomial.map_mul, map_C, map_natCast, hw, prod]
  · apply Polynomial.map_injective O.subtype Subtype.val_injective
    simpa only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_pow, hw] using eq

end BitCMDivide

set_option linter.hashCommand false in
#print axioms BitCMDivide.divide
