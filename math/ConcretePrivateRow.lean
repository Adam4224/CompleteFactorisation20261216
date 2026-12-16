module

public import ConcreteLocalizedMultiplier

@[expose] public section

/-! Astra 6.2. Feed the multiplier of an oriented basis of I T² into
the exact private row type. The two integer divisions are exact by
the actual product-ideal norm certificate. -/
noncomputable section
namespace ConcretePrivateRow
open ConcretePrivateMultiplier PrivateLocalization PrivateRepresentative
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open scoped nonZeroDivisors

theorem divisions {d : ℤ} (z w : Zsqrtd d) (cert : PrivateIdealNorm.witness (pair z w) (index z w)) :
    index z w∣norm z ∧ index z w∣dot z w := by
  let L:=pair z w
  have mz : z∈L:=(le_sup_left : Ideal.span {z}≤L) (Ideal.subset_span (Set.mem_singleton z))
  have mw : w∈L:=(le_sup_right : Ideal.span {w}≤L) (Ideal.subset_span (Set.mem_singleton w))
  have conjz : star z∈PrivateIdealNorm.conjugate L :=
    Ideal.mem_map_of_mem (starRingEnd (Zsqrtd d)) mz
  have projected (x : Zsqrtd d) (hx : x∈L) : index z w∣(star z*x).re := by
    have inP : x*star z∈Ideal.span {(index z w:Zsqrtd d)} := cert ▸ Ideal.mul_mem_mul hx conjz
    obtain ⟨t,eq⟩:=Ideal.mem_span_singleton.mp inP
    refine ⟨t.re,?_⟩
    rw [mul_comm (star z) x,eq]
    simp
  obtain ⟨a,b⟩:=conjugateProducts z w
  constructor
  · simpa only [a,Zsqrtd.re_intCast] using projected z mz
  · simpa only [b] using projected w mw

theorem ofBasis {u v : ℕ} [Fact (2<u)] [Fact (2<v)] (I T J : NormRep u v)
    (z w : R u v) (basis : I.integral*T.integral^2=pair z w)
    (det : index z w=(I.norm:ℤ)*(T.norm:ℤ)^2)
    (endpoint : J.integral=pair (leading z w:R u v) (QuadraticIdeals.shift _ (middle z w)))
    (lead : leading z w=(J.norm:ℤ))
    (iu : IsUnit (I.norm:A u v)) (tu : IsUnit (T.norm:A u v)) (ju : IsUnit (J.norm:A u v)) :
    ∃ r : RowReduction I J T.classOf,r.T=T ∧
      observe (eval u v) (r.γ:Local (eval u v))*((I.norm:A u v)*(T.norm:A u v)^2)=eval u v (star z) := by
  have cert:=PrivateIdealNorm.multiply I.normCert (PrivateIdealNorm.multiply T.normCert T.normCert)
  have divs:=divisions z w (by simpa only [←basis,det,pow_two] using cert)
  have eb : eval u v (index z w:R u v)=(I.norm:A u v)*(T.norm:A u v)^2 := by
    simp only [det,Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_mul,map_pow,map_natCast]
  have ea : eval u v (leading z w:R u v)=(J.norm:A u v) := by simp only [lead,Int.cast_natCast,map_natCast]
  have ub : IsUnit (eval u v (index z w:R u v)):=eb.symm ▸ iu.mul (tu.pow 2)
  have ua : IsUnit (eval u v (leading z w:R u v)):=ea.symm ▸ ju
  let L:=I.unitIdeal*T.unitIdeal^2
  have base : (L:frac (R u v))=↑(pair z w) := by
    simp only [L,←basis,pow_two,Units.val_mul,I.integralEq,T.integralEq,FractionalIdeal.coeIdeal_mul]
  obtain ⟨ux,rel,observed⟩:=ConcreteLocalizedMultiplier.oriented (eval u v) z w divs.1 divs.2 ub ua
    L J.unitIdeal base (by rw [J.integralEq,endpoint])
  refine ⟨⟨T,rfl,tu,_,rel⟩,rfl,?_⟩
  exact eb ▸ observed
end ConcretePrivateRow
set_option linter.hashCommand false in
#print axioms ConcretePrivateRow.ofBasis
