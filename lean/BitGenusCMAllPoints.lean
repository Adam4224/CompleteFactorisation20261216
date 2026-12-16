module

public import BitGenusCMIterate

@[expose] public section

/-! The periodic group is exactly the set of projective points defined over finite extensions for the constructed Frobenius. -/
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


open Projective
def Fr : ProjectiveSurface D J →+ ProjectiveSurface D J := (lift D J).power.hom

theorem Fr_embed (x : A J) : Fr D J (embed D J x) = embed D J (F J x) := by
  apply Eq.trans ((lift D J).power.on_param (representative D J x))
  exact (embed_eq D J ((rep_iter D J x 1).trans (points_F D.choice J x).symm)).symm

theorem Fr_iter (x : A J) (n : ℕ) :
    (Fr D J)^[n] (embed D J x) = embed D J ((F J)^[n] x) :=
  ((show Function.Semiconj (embed D J) (F J) (Fr D J) from fun y => (Fr_embed D J y).symm).iterate_right n x).symm

theorem all_fixed (ord : ¬ (p:ℤ) ∣ b) {n : ℕ} (hn : 0 < n)
    {y : ProjectiveSurface D J} (hy : (Fr D J)^[n] y = y) :
    ∃ x, (F J)^[n] x = x ∧ embed D J x = y := by
  let l := lift D J
  let P := (l.power.iter n)
  let := finite_fixed J R ord n hn
  have v (x : ProjectiveSurface D J) : P.hom x = (Fr D J)^[n] x := l.power.iter_hom n x
  refine Model.exhaust ((F J)^[n]) P.hom (embed D J) (injective D J ord)
    (fun x => (v _).trans (Fr_iter D J x n)) (count_lower J ord hn D.choice)
    ?_ ((v y).trans hy)
  intro X inst Y fix inj
  exact (frame D J).fixed_bound P (l.power.iter_form l.homogeneous n) (lang D J ord hn) fix inj

theorem image_iff (ord : ¬ (p:ℤ) ∣ b) (y : ProjectiveSurface D J) :
    (∃ x, embed D J x = y) ↔ ∃ n : ℕ, 0 < n ∧ (Fr D J)^[n] y = y := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,hn,e⟩ := x.property
    exact ⟨n,hn,(Fr_iter D J x n).trans
      (congrArg (embed D J) (Subtype.ext ((iterate_val J n x).trans e)))⟩
  · rintro ⟨n,hn,e⟩
    obtain ⟨x,_,h⟩ := all_fixed D J ord hn e
    exact ⟨x,h⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.image_iff
