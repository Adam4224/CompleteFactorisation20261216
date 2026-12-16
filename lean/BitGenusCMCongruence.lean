module

public import BitGenusCMRealAction
public import BitGenusCMPellAction

@[expose] public section

/-! There are lattice automorphisms given in both directions by Frobenius expressions, fixing arbitrarily prescribed finite sets and having only finitely many fixed points. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


omit [Fact p.Prime] in
theorem annihilator (C : CMChoice R) (s : Finset (A J)) :
    ∃ k : ℕ, 0 < k ∧ ∀ x ∈ s, k • x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert y s _ ih =>
    obtain ⟨m,p,h⟩ := ih
    obtain ⟨k,hk,v⟩ := (torsion_image C J (points C J y)).mp ⟨y.val,rfl⟩
    have z : k.natAbs • points C J y = 0 := by
      rcases le_total 0 k with a|a
      · rwa [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg a]
      rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonpos a,neg_smul,v,neg_zero]
    refine ⟨m*k.natAbs,Nat.mul_pos p (Int.natAbs_pos.mpr hk),?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|t
    · apply points_injective C J
      rw [map_nsmul,mul_smul,z,smul_zero,map_zero]
    · rw [mul_comm,mul_smul,h _ t,smul_zero]

include D in
theorem congruence (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
    {n : ℕ} (hn : 0 < n) (s : Finset (A J)) :
    ∃ f : A J ≃+ A J, Word (powerAct J n) f.toAddMonoidHom ∧
      Word (powerAct J n) f.symm.toAddMonoidHom ∧ (∀ x ∈ s, f x = x) ∧
      {x | f x = x}.Finite := by
  obtain ⟨k,hk,all⟩ := annihilator J D.choice s
  obtain ⟨m,u,hm,w,t⟩ := real_word J (R := R) ord reg hn
  obtain ⟨c,e,g,r,h⟩ := pell R m k hm hk
  obtain ⟨f,a,l,v,y⟩ := word_unit w t r h
  refine ⟨f,a,l,fun x hx => v x (by rw [natCast_zsmul,all x hx]),?_⟩
  have p : 0 < (2*c-2).toNat := by omega
  refine Set.Finite.of_injOn ?_ (points_injective D.choice J).injOn ((surface D J).division_finite p)
  intro x hx
  change (2*c-2).toNat • points D.choice J x = 0
  rw [← map_nsmul,← natCast_zsmul,Int.toNat_of_nonneg (by omega : 0 ≤ 2*c-2),y x hx,map_zero]
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.congruence
