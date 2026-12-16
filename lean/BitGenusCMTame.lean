module

public import BitGenusCMPrime

@[expose] public section

/-! Every prime-to-p division point is Frobenius-periodic. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

theorem tame (ord : ¬ (p:ℤ) ∣ b) {n : ℕ} (hn : 0 < n) (hp : p.Coprime n)
    {x : (surface D J).Torus} (hx : n • x = 0) : ∃ u, points D.choice J u = x := by
  let L := surface D J
  let K := {x : L.Torus | n • x = 0}
  let : Finite K := L.division_finite hn
  let f : K → K := fun y => ⟨φ D.choice J y.val,by
    change n • φ D.choice J y.val = 0
    rw [← map_nsmul,show n • y.val = 0 from y.property,map_zero]⟩
  have inj : Function.Injective f := by
    intro y z e
    have h : φ D.choice J (y.val-z.val) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Subtype.val e))
    have pz : p • (y.val-z.val) = 0 := by rw [← (φψ D.choice J _).2,h,map_zero]
    have nz : n • (y.val-z.val) = 0 := by
      rw [smul_sub,show n • y.val = 0 from y.property,show n • z.val = 0 from z.property,sub_zero]
    apply Subtype.ext
    apply sub_eq_zero.mp
    have ez := Nat.gcd_eq_gcd_ab p n
    rw [hp.gcd_eq_one,Nat.cast_one,mul_comm (p:ℤ),mul_comm (n:ℤ)] at ez
    calc
      _ = (1:ℤ) • (y.val-z.val) := (one_smul _ _).symm
      _ = 0 := by rw [ez,add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,
                        pz,nz,smul_zero,smul_zero,add_zero]
  let e : Equiv.Perm K := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have sem : Function.Semiconj (Subtype.val : K → L.Torus) e (φ D.choice J) := fun _ => rfl
  have h := sem.iterate_right (orderOf e) ⟨x,hx⟩
  rw [← Equiv.Perm.coe_pow,pow_orderOf_eq_one] at h
  exact (points_image D.choice J ord x).mpr ⟨orderOf e,orderOf_pos e,h.symm⟩

theorem tame_two (ord : ¬ (p:ℤ) ∣ b)
    {x : (surface D J).Torus} (hx : (2:ℕ) • x = 0) : ∃ u, points D.choice J u = x :=
  tame D J ord (by decide : 0 < 2) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by have := R.large; omega))) hx

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.tame
