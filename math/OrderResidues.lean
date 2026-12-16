module

public import HenselCertificate
public import FiniteRootSeeds
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Chinese remaindering the finite-field seeds in the power order. -/
open Polynomial
open scoped Classical
namespace OrderResidues

/-- The exact mod-p residue ring of the integer power order. -/
noncomputable def residueEquiv (g : ℤ[X]) (p : ℕ) :
    (AdjoinRoot g ⧸ Ideal.span {(p:AdjoinRoot g)}) ≃+* AdjoinRoot (g.map (Int.castRingHom (ZMod p))) := by
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  let e := Int.quotientSpanNatEquivZMod p
  let c := Polynomial.mapEquiv e
  have coeff : I.map (AdjoinRoot.of g) = Ideal.span {(p:AdjoinRoot g)} := by
    change (Ideal.span {(p:ℤ)}).map _ = _
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  refine (Ideal.quotEquivOfEq coeff.symm).trans ((AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I g).trans ?_)
  apply Ideal.quotientEquiv _ _ c
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {g.map (Int.castRingHom (ZMod p))} =
    Ideal.span {(g.map (Ideal.Quotient.mk I)).map e.toRingHom}
  rw [map_map,RingHom.ext_int (e.toRingHom.comp _) (Int.castRingHom (ZMod p))]

noncomputable def reduce (g : ℤ[X]) (p : ℕ) : AdjoinRoot g →+* AdjoinRoot (g.map (Int.castRingHom (ZMod p))) :=
  (residueEquiv g p).toRingHom.comp (Ideal.Quotient.mk _)

theorem reduceSurjective (g : ℤ[X]) (p : ℕ) : Function.Surjective (reduce g p) :=
  (residueEquiv g p).surjective.comp Ideal.Quotient.mk_surjective

theorem equalResidues (g : ℤ[X]) (p : ℕ) (x y : AdjoinRoot g) :
    reduce g p x = reduce g p y ↔ (p:AdjoinRoot g) ∣ x-y := by
  change residueEquiv g p (Ideal.Quotient.mk _ x) = residueEquiv g p (Ideal.Quotient.mk _ y) ↔ _
  rw [(residueEquiv g p).injective.eq_iff,Ideal.Quotient.eq,Ideal.mem_span_singleton]

/-- The CRT uses a checked factorisation into coprime factors. An
irreducibility proof supplies the field operations in each component. -/
noncomputable def polyCRT {F : Type*} [Field F] {ι : Type*} [Fintype ι] (f : ι → F[X])
    (cop : Pairwise fun i j => IsCoprime (f i) (f j)) :
    AdjoinRoot (∏ i,f i) ≃+* ((i : ι) → AdjoinRoot (f i)) := by
  refine (Ideal.quotEquivOfEq (Ideal.iInf_span_singleton (I:=f) (fun i j hij => cop hij)).symm).trans ?_
  exact Ideal.quotientInfRingEquivPiQuotient (fun i => Ideal.span {f i})
    (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (cop hij))


theorem reduce_mk (g f : ℤ[X]) (p : ℕ) :
    reduce g p (AdjoinRoot.mk g f) =
      AdjoinRoot.mk (g.map (Int.castRingHom (ZMod p))) (f.map (Int.castRingHom (ZMod p))) := by
  simp only [reduce,residueEquiv,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_trans,Function.comp_apply,RingEquiv.coe_toRingHom,Ideal.quotEquivOfEq_mk,
    AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot_mk_of,Ideal.quotientEquiv_mk]
  change AdjoinRoot.mk _ ((f.map _).map _) = AdjoinRoot.mk _ _
  rw [map_map]
  exact congrArg (AdjoinRoot.mk _) (congrArg (fun h : ℤ →+* ZMod p => f.map h) (RingHom.ext_int _ _))

noncomputable def liftPoly {p : ℕ} [NeZero p] (f : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ f.support,monomial i (((f.coeff i).val:ℕ):ℤ)

theorem mapLiftPoly {p : ℕ} [NeZero p] (f : (ZMod p)[X]) :
    (liftPoly f).map (Int.castRingHom (ZMod p))=f := by
  rw [liftPoly,Polynomial.map_sum]
  simp only [map_monomial,eq_intCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact Polynomial.sum_monomial_eq f

noncomputable def lift {g : ℤ[X]} (hg : g.Monic) (p : ℕ) [NeZero p]
    (x : AdjoinRoot (g.map (Int.castRingHom (ZMod p)))) : AdjoinRoot g :=
  AdjoinRoot.mk g (liftPoly (AdjoinRoot.modByMonicHom (hg.map (Int.castRingHom (ZMod p))) x))

theorem reduceLift {g : ℤ[X]} (hg : g.Monic) (p : ℕ) [NeZero p]
    (x : AdjoinRoot (g.map (Int.castRingHom (ZMod p)))) : reduce g p (lift hg p x)=x := by
  rw [lift,reduce_mk,mapLiftPoly]
  exact AdjoinRoot.mk_leftInverse _ x

#print axioms reduceLift

#print axioms equalResidues
#print axioms polyCRT
end OrderResidues
