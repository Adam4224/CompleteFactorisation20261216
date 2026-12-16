module

public import BitGenusCMGraphRestriction

@[expose] public section

/-! The graph of an inverse periodic isomorphism has quadratic growth even
after adjoining a comparison map of bounded growth. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open Projective
variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
variable {e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S}

theorem PeriodicIso.graph_growth (u : PeriodicIso P Q) (v : A J →+ A I)
    (bound : Growth (tensor (coords D J) (fun z => coords D I (v z)))) :
    Growth (tensor (tensor (coords D J) (fun z => coords D I (v z)))
      (fun z => coords D I (u.iso.symm z))) := by
  let U := coords D J
  let V := fun z => coords D I (v z)
  let T := thetaSet D J ord reg
  have law := (coords_law D J).product ((coords_law D I).comp v)
  have left : Maps (tensor U V) U 1 := Maps.left U (fun _ => (coords_law D I).ne _)
  refine law.graph ((coords_law D I).comp u.iso.symm.toAddMonoidHom)
    T (rich D J ord reg) (e := 1*2) ?_ bound
    ((left.pre (fun x : T.S => x.val)).trans u.inv_chart)
  intro x hx
  obtain ⟨f,r,n,h⟩ := coords_cut D J ord reg x hx
  obtain ⟨c,t,a⟩ := left x
  exact ⟨_,Maps.pull a r,mul_ne_zero (pow_ne_zero _ t) n,
    fun y m => by rw [h _ m,mul_zero]⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.PeriodicIso.graph_growth
