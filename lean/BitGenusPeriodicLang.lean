module

public import BitGenusPeriodic

@[expose] public section

/-! Lang surjectivity on the periodic quotient, including the characteristic
part. This permits rational translation of a geometric theta divisor. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

section
variable {M : Type} [AddCommGroup M] (u : Module.End ℤ M)

theorem translates {y w : M} {s : ℕ} (hy : (u^s) y - y = w)
    (hw : (u^s) w = w) (k : ℕ) :
    (u^(s*k)) y = y + k • w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, sub_eq_iff_eq_add'.mp hy, map_add,
      ih,multiple u hw k,add_assoc,add_nsmul,one_nsmul]

/-- If uⁿ−1 has finite kernel, a preimage of a periodic point under it
is periodic. No finite generation of the ambient group is needed. -/
theorem periodic_preimage {n : ℕ} (hn : 0 < n)
    (fin : Finite {x : periodic u // (act u)^[n] x = x})
    {y : M} (h : (u^n) y - y ∈ periodic u) : y ∈ periodic u := by
  obtain ⟨m,hm,hz⟩ := h
  let s := m*n
  let w := (u^s) y - y
  have hs : (u^s) ((u^n) y - y) = (u^n) y - y := multiple u hz n
  have hw : (u^n) w = w := by
    rw [map_sub,← mul_apply_eq_comp,← pow_add, Nat.add_comm, pow_add, mul_apply_eq_comp]
    rw [map_sub] at hs
    unfold w
    calc
      _ = ((u^s) ((u^n) y) - (u^s) y) + (u^s) y - (u^n) y := by abel
      _ = _ := by rw [hs]; abel
  let K := LinearMap.ker (u^n - 1)
  let emb : ↥K → {x : periodic u // (act u)^[n] x = x} := fun x => by
    have hx : (u^n) x.val = x.val := sub_eq_zero.mp x.property
    exact ⟨⟨x.val,n,hn,hx⟩,Subtype.ext ((act_iterate u n _).trans hx)⟩
  let : Finite ↥K := Finite.of_injective emb
    (fun x y he => Subtype.ext (congrArg (fun z => z.val.val) he))
  let W : ↥K := ⟨w,sub_eq_zero.mpr hw⟩
  have kill : addOrderOf W • w = 0 :=
    congrArg (fun z : ↥K => z.val) (addOrderOf_nsmul_eq_zero W)
  have hw' : (u^s) w = w := by
    unfold s
    rw [Nat.mul_comm]
    exact multiple u hw m
  refine ⟨s * addOrderOf W, Nat.mul_pos (Nat.mul_pos hm hn) (addOrderOf_pos W), ?_⟩
  rw [translates u (show (u^s) y - y = w from rfl) hw',kill,add_zero]

end

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (I : Pairs p a b)

theorem lang (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b)
    {n : ℕ} (hn : 0 < n) (x : A I) : ∃ y : A I, (F I)^[n] y - y = x := by
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
  let t := divide (unit R ord hn) z
  let y := residue I t
  have hy : (ambientF I ^ n) y - y = x.val := by
    unfold y
    rw [pow_residue]
    change residue I (LPPWeilFieldModel.rationalRoot p a b ^ n * t - t) = _
    rw [← sub_one_mul,show (rationalRoot p a b ^ n - 1) * t = z from clear _ _]
    exact hz
  have per := periodic_preimage (ambientF I) hn (finite_fixed I R ord n hn)
    (y := y) (by rw [hy]; exact x.property)
  refine ⟨⟨y,per⟩,Subtype.ext ?_⟩
  change ((F I)^[n] (⟨y,per⟩ : A I)).val - y = x.val
  rw [iterate_val]
  exact hy

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.lang
