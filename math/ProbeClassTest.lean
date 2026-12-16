module

public import SignedCertificates

@[expose] public section

/-! Astra 6.2. Equality of the prime-field tests of all integral unit
representatives of a square class, and its application to actual public probes. -/
noncomputable section
namespace ProbeClassTest
open Polynomial NumberField SignedCertificates PublicFieldSquares IsDedekindDomain
open scoped NumberField Classical
variable {K : Type*} [Field K] [NumberField K]

theorem crossSquare {a b : 𝓞 K} {u v : Kˣ} (au : (u:K)=algebraMap (𝓞 K) K a)
    (bv : (v:K)=algebraMap (𝓞 K) K b) (same : (QuotientGroup.mk u:SquareClass K)=QuotientGroup.mk v) :
    ∃z : 𝓞 K,z^2=a*b := by
  have eq : (QuotientGroup.mk (u/v):SquareClass K)=1 := by
    change (QuotientGroup.mk' (powMonoidHom 2:Kˣ→*Kˣ).range) (u/v)=1
    rw [_root_.map_div];change (QuotientGroup.mk u:SquareClass K)/QuotientGroup.mk v=1;rw [same,div_self']
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff (u/v)).mp eq
  have pw : (w:K)^2=(u:K)/(v:K) := by simpa using congrArg Units.val (show w^2=u/v from hw)
  have h : ((w:K)*(v:K))^2=algebraMap (𝓞 K) K (a*b) := by
    rw [mul_pow,pw,map_mul,←au,←bv];field_simp <;> ring
  have iw := IsIntegral.of_pow (show 0<2 by decide) (h.symm ▸ RingOfIntegers.isIntegral_coe (a*b))
  let z : 𝓞 K := ⟨(w:K)*(v:K),iw⟩
  refine ⟨z, RingOfIntegers.coe_injective ?_⟩
  change algebraMap (𝓞 K) K (z^2) = algebraMap (𝓞 K) K (a*b)
  rw [map_pow]
  exact h

theorem symbol {p : ℕ} [Fact p.Prime] (φ : 𝓞 K →+* ZMod p) {a b : 𝓞 K} {u v : Kˣ}
    (au : (u:K)=algebraMap (𝓞 K) K a) (bv : (v:K)=algebraMap (𝓞 K) K b)
    (same : (QuotientGroup.mk u:SquareClass K)=QuotientGroup.mk v) (az : φ a≠0) (bz : φ b≠0) :
    quadraticChar (ZMod p) (φ a)=quadraticChar (ZMod p) (φ b) := by
  obtain ⟨z,hz⟩ := crossSquare au bv same
  have square := congrArg φ hz
  simp only [map_pow,map_mul] at square
  have nz : φ z≠0 := by intro h;rw [h,zero_pow (by decide : 2≠0)] at square;exact (mul_ne_zero az bz) square.symm
  have q := congrArg (quadraticChar (ZMod p)) square
  rw [quadraticChar_sq_one' nz,map_mul] at q
  rcases quadraticChar_dichotomy az with x|x <;> rcases quadraticChar_dichotomy bz with y|y <;> rw [x,y] at q ⊢ <;> norm_num at *

theorem polynomial {p : ℕ} [Fact p.Prime] (φ : 𝓞 K →+* ZMod p) (b : 𝓞 K) (h : ℤ[X]) :
    φ (aeval b h)=aeval (φ b) h := by
  change φ (h.eval₂ (Int.castRingHom (𝓞 K)) b)=h.eval₂ (Int.castRingHom (ZMod p)) (φ b)
  rw [Polynomial.hom_eval₂,Subsingleton.elim (φ.comp (Int.castRingHom (𝓞 K))) (Int.castRingHom (ZMod p))]

def Hits {f : ℤ[X]} (b : 𝓞 K) (A : ℤ) (P : Probe f) (c : SquareClass K) : Prop :=
  ∃φ : 𝓞 K →+* ZMod P.p,φ b=(A:ZMod P.p)*P.r ∧
    ∃a : 𝓞 K,∃u : Kˣ,(u:K)=algebraMap (𝓞 K) K a ∧ QuotientGroup.mk u=c ∧ φ a≠0 ∧ P.symbol (φ a)= -1

theorem usable {J : Type*} (b : 𝓞 K) (A : ℤ) (f : ℤ[X]) (keep : ℕ→Prop) (P : J→Probe f)
    (detect : ∀c∈@selmerGroup (𝓞 K) _ _ K _ _ _ (PublicIdealParity.badPlaces K (minpoly ℤ b) A keep) 2,
      c≠1 → ∃j,Hits b A (P j) c) : Usable b f A keep P := by
  intro h t ht hc unit nz
  obtain ⟨j,φ,φb,a,u,au,same,az,negative⟩ := detect _ hc nz
  letI : Fact (P j).p.Prime := ⟨(P j).prime⟩
  have ev := polynomial φ b h
  rw [φb] at ev
  have eq := symbol φ au ht same az (ev ▸ unit j)
  refine ⟨j,?_⟩
  change quadraticChar (ZMod (P j).p) _= -1
  rw [←ev,←eq];exact negative

end ProbeClassTest
#print axioms ProbeClassTest.symbol
#print axioms ProbeClassTest.usable
