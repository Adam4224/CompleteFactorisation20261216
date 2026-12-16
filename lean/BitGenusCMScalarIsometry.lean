module

public import BitGenusCMAdjointQuotient
public import BitGenusCMOrdinaryDivision

@[expose] public section

/-! Remove the common multiplier. The integral adjoint in the forward
direction has Rosati weight exactly four and commutes with Frobenius. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} {I J L : Pairs p a b} {c d : CM p a b}
open LPPNativeDeligne BitGenusRosati LPPWeilBox
open LPPIntegralFrobenius LPPIntegralTrace LPPPrincipalLattice
variable (R : Regular p a b) {m : ℕ}

theorem adjoint_cancel (h : Hom I J) (f : Hom J I) (e : ∀ x, m • f x = adjoint R h x)
    (y : I.1.ideal) : m • adjoint R f y = h y := by
  apply (pol R J).injective
  apply LinearMap.ext
  intro x
  rw [map_nsmul,LinearMap.smul_apply,adjoint_spec,← map_nsmul,e,pol_swap R y,
    adjoint_spec,pol_swap R x,neg_neg]

theorem weight_four (f : Hom J I) (e : ∀ x, adjoint R f (f x) = x) : weight R f = 4 := by
  have free := freeRankFour R.large R.box R.regular J.1.ideal J.1.beta J.1.product
  let : Module.Free ℤ J.1.ideal := free.1
  let : Module.Finite ℤ J.1.ideal := free.2.1
  have t : (adjoint R f).comp f = LinearMap.id := LinearMap.ext e
  rw [weight,t,LinearMap.trace_id,free.2.2]
  rfl

theorem divided_small (h : Sends I J c) (g : Sends J I d)
    (dual : g.lattice = adjoint R h.lattice) (prod : d*c = ((m*m:ℕ):CM p a b))
    (hm : 0 < m) (f : Hom J I) (quot : ∀ x, m • f x = g.lattice x) :
    SmallMap R J I := by
  have v := adjoint_cancel R h.lattice f (m := m) (fun x => (quot x).trans (by rw [dual]))
  have iso (x) : adjoint R f (f x) = x := by
    apply lattice_cancel J (Nat.mul_pos hm hm)
    dsimp only
    rw [mul_smul,v,← map_nsmul,quot,h.opposite_lattice g prod x]
  have four := weight_four R f iso
  refine ⟨1,by decide,f,?_,?_,four.le⟩
  · intro z
    have e := iso (latticeBasis R J 0)
    rw [z,LinearMap.zero_apply,map_zero] at e
    exact (latticeBasis R J).ne_zero 0 e.symm
  intro x
  apply lattice_cancel I hm
  dsimp only
  rw [quot,← map_nsmul,quot,g.intertwines 1]

theorem integral_inverse [Fact p.Prime] (ord : ¬(p:ℤ) ∣ b)
    (h : Sends I J c) (α : A I ≃+ A J) (hm : 0 < m) (e : h.induced = m • α.toAddMonoidHom)
    (scaled : ∀ x, adjoint R h.lattice (h.lattice x) = (m*m) • x) :
    SmallMap R J I := by
  obtain ⟨d,g,v,s⟩ := h.dual_witness R hm scaled
  have t := h.dual_action R g α hm e s
  obtain ⟨f,b⟩ := remove_denominator R ord h g v hm (fun x hx => by
    rw [e,AddMonoidHom.smul_apply,← map_nsmul,hx,map_zero]) (fun y hy => by
    rw [t,AddMonoidHom.smul_apply,← map_nsmul,hy,map_zero])
  exact divided_small R h g v s hm f b

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.integral_inverse
