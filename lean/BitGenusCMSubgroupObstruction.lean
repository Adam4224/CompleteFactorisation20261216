module

public import BitGenusCMComponentCycle

@[expose] public section

/-! The precise subgroup obstruction for the polarized lattice construction. -/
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


open Projective HomRing

def Flat := ∃ H : AddSubgroup (A J), Infinite H ∧
  (∃ n : ℕ, 0 < n ∧ ∀ a ∈ H, (F J)^[n] a ∈ H) ∧
  ∃ y : ProjectiveSurface D J, ∀ a ∈ H, y + embed D J a ∈ projectiveTheta D J

variable (ord : ¬(p:ℤ) ∣ b)

theorem flat_of_exception (inf : (exceptional D J).Infinite) : Flat D J := by
  let := characteristic D
  let := residue_closed D.place.V
  let T := frame D J
  let P := (lift D J).power
  obtain ⟨x,hx⟩ := T.outside
  have fin : (components T.model (projectiveTheta D J)).Finite :=
    finitely_many T.regular (fun _ _ => T.upper) T.linear hx (fun _ h => h)
  obtain ⟨m,h⟩ := (lift D J).stability
  let t := (surface D J).hpoint m
  have stable (y) (hy : y ∈ projectiveTheta D J) :
      P.hom y + P.hom (T.uniformize t) ∈ projectiveTheta D J := by
    rw [← map_add]
    apply (h _).mpr
    change y + T.uniformize t + T.uniformize t ∈ projectiveTheta D J
    rw [add_assoc,← map_add,(surface D J).hp_twice,T.per_zero,add_zero]
    exact hy
  obtain ⟨H,i,g,y,u⟩ := HomRing.obstruction (embed D J) T.regular T.finite_indices fin inf P
    (lift D J).homogeneous (lift D J).power_inj (F J).toAddMonoidHom (F J).injective
    (Fr_embed D J) _ stable
  exact ⟨H,i,g,y,fun a ha => u a ha T.linear (fun _ m => m)⟩

include ord in
theorem proper_iff : ProperIntersections D J ↔ ¬Flat D J := by
  refine ⟨fun p h => ?_,fun h => proper_generic D J ord (not_not.mp fun i =>
    h (flat_of_exception D J i))⟩
  obtain ⟨H,i,_,y,u⟩ := h
  obtain ⟨t,nt⟩ := exists_ne (0 : H)
  have fin := p t.val (fun e => nt (Subtype.ext e))
  let f := fun a : H => y + embed D J a.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (injective D J ord (add_left_cancel e))
  apply (Set.infinite_range_of_injective inj)
  refine fin.subset ?_
  rintro _ ⟨a,rfl⟩
  refine ⟨u _ a.property,?_⟩
  unfold f
  rw [add_assoc,← map_add]
  exact u _ (H.add_mem a.property t.property)
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.proper_iff
