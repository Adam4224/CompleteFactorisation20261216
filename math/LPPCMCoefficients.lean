module

public import LPPCMMajorOrder
public import LPPLinearIndexTower

@[expose] public section

/-! Astra 6.2. Real coefficients in the intermediate order
O_{K+}[π] as the literal additive lattice O_{K+} ⊕ O_{K+} π.
Its inclusions compute the conductor-related index identity of LPP II §7.4. -/
noncomputable section
namespace LPPCMCoefficients
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPIntegralTrace LPPQuadraticOrder LPPTraceField LPPIntegralDiscriminant
open LPPTraceDualLattice LPPCMMajorOrder LPPOrderIndex NumberField Polynomial
open scoped Polynomial
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1400000
set_option synthInstance.maxSize 250

variable {p : ℕ} {a b : ℤ}

theorem fullMap_pi (R : Regular p a b) : fullMap R (unitRoot (p:ℤ) a b)=pi p a b := by
  change (quarticEquiv R.large R.box R.regular).symm (rationalRoot p a b)=_
  rw [←quarticEquivRoot R.large R.box R.regular,AlgEquiv.symm_apply_apply,pi]

theorem fullMap_gen (R : Regular p a b) :
    fullMap R (rMap (p:ℤ) a b (gen a b))=sigma R.large R.box R.regular := by
  change (quarticEquiv R.large R.box R.regular).symm
    (includeInt (p:ℤ) a b (rMap (p:ℤ) a b (gen a b)))=_
  rw [←sigmaImage R.large R.box R.regular,AlgEquiv.symm_apply_apply]

theorem real_commutes (R : Regular p a b) (x : RealOrder a b) :
    fullMap R (rMap (p:ℤ) a b x)=traceEmbed R.large R.box R.regular (realMap a b x) := by
  conv_lhs => rw [←coordinateExpand a b x]
  conv_rhs => rw [←coordinateExpand a b x]
  change fullMap R (rMap (p:ℤ) a b (zMap a b _+zMap a b _*gen a b))=
    traceEmbed R.large R.box R.regular (realMap a b (zMap a b _+zMap a b _*gen a b))
  have scalar (n : ℤ) : fullMap R (rMap (p:ℤ) a b (zMap a b n)) =
      (n : QuarticField p a b) :=
    map_intCast ((fullMap R).comp ((rMap (p:ℤ) a b).comp (zMap a b))) n
  simp only [map_add,map_mul,fullMap_gen,realMap_zMap,realMap_gen,traceEmbedGen,AlgHom.commutes]
  congr 1
  · exact scalar _
  · congr 1
    exact scalar _

section Relative
variable [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

def integerEmbed (R : Regular p a b) : (𝓞 (TraceOrder a b)) →ₐ[ℤ] 𝓞 (QuarticField p a b) := by
  let g := ((traceEmbed R.large R.box R.regular).toRingHom.comp
    (algebraMap (𝓞 (TraceOrder a b)) (TraceOrder a b))).toIntAlgHom
  exact g.codRestrict (integralClosure ℤ (QuarticField p a b))
    (fun x=>x.isIntegral_coe.map (traceEmbed R.large R.box R.regular).toRingHom.toIntAlgHom)

def integerPi (R : Regular p a b) : 𝓞 (QuarticField p a b) :=
  intoIntegers (fullBasis (p:ℤ) a b) (fullMap R) (unitRoot (p:ℤ) a b)

def coefficientMap (R : Regular p a b) :
    (𝓞 (TraceOrder a b) × 𝓞 (TraceOrder a b)) →ₗ[ℤ] 𝓞 (QuarticField p a b) :=
  (integerEmbed R).toLinearMap.coprod
    ((LinearMap.mulRight ℤ (integerPi R)).comp (integerEmbed R).toLinearMap)

theorem coefficient_apply (R : Regular p a b) (u v : 𝓞 (TraceOrder a b)) :
    ((coefficientMap R (u,v) : 𝓞 (QuarticField p a b)) : QuarticField p a b)=
      traceEmbed R.large R.box R.regular (u:TraceOrder a b)+
      traceEmbed R.large R.box R.regular (v:TraceOrder a b)*pi p a b := by
  change traceEmbed R.large R.box R.regular (u:TraceOrder a b)+
    traceEmbed R.large R.box R.regular (v:TraceOrder a b)*fullMap R (unitRoot (p:ℤ) a b)=_
  rw [fullMap_pi]

theorem coefficient_inj (R : Regular p a b) : Function.Injective (coefficientMap R) := by
  apply (injective_iff_map_eq_zero (coefficientMap R)).mpr
  rintro ⟨u,v⟩ eq
  have eqF : traceEmbed R.large R.box R.regular (u:TraceOrder a b)+
      traceEmbed R.large R.box R.regular (v:TraceOrder a b)*pi p a b=0 := by
    have h := congrArg (algebraMap (𝓞 (QuarticField p a b)) (QuarticField p a b)) eq
    exact (coefficient_apply R u v).symm.trans (h.trans (map_zero _))
  obtain ⟨f⟩ := complexExists p a b
  let fT := f.comp (traceEmbed R.large R.box R.regular)
  have real (x : TraceOrder a b) : (fT x).im=0 :=
    imageReal R.large R.box R.regular f ⟨x,rfl⟩
  have v0 : v=0 := by
    have H := congrArg Complex.im (congrArg f eqF)
    simp only [map_add,map_mul,map_zero,Complex.add_im,Complex.mul_im,Complex.zero_im] at H
    change (fT (u:TraceOrder a b)).im+
      ((fT (v:TraceOrder a b)).re*(f (pi p a b)).im+
      (fT (v:TraceOrder a b)).im*(f (pi p a b)).re)=0 at H
    rw [real,real,zero_mul,add_zero,zero_add] at H
    have re := (mul_eq_zero.mp H).resolve_right (piNonreal R.large R.box f)
    have zr : fT (v:TraceOrder a b)=0 := Complex.ext re (real _)
    apply RingOfIntegers.ext
    exact fT.injective (zr.trans (map_zero fT).symm)
  have u0 : u=0 := by
    have zz := eqF
    rw [v0] at zz
    change traceEmbed R.large R.box R.regular (u:TraceOrder a b)+
      traceEmbed R.large R.box R.regular (0:TraceOrder a b)*pi p a b=0 at zz
    rw [map_zero,zero_mul,add_zero] at zz
    apply RingOfIntegers.ext
    exact (traceEmbed R.large R.box R.regular).injective (zz.trans (map_zero _).symm)
  exact Prod.ext u0 v0

def realLinear (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] :
    RealOrder a b →ₗ[ℤ] 𝓞 (TraceOrder a b) :=
  (intoIntegers (basis a b) (realMap a b)).toLinearMap

theorem realLinear_inj : Function.Injective (realLinear a b) :=
  into_injective (basis a b) (realMap a b) (realMap_inj a b)

def fullLinear (R : Regular p a b) : FullOrder (p:ℤ) a b →ₗ[ℤ] 𝓞 (QuarticField p a b) :=
  (intoIntegers (fullBasis (p:ℤ) a b) (fullMap R)).toLinearMap

theorem affine (R : Regular p a b) (u v : RealOrder a b) :
    coefficientMap R (realLinear a b u,realLinear a b v)=
      fullLinear R (rMap (p:ℤ) a b u+rMap (p:ℤ) a b v*unitRoot (p:ℤ) a b) := by
  apply RingOfIntegers.ext
  rw [coefficient_apply]
  change traceEmbed R.large R.box R.regular (realMap a b u)+
    traceEmbed R.large R.box R.regular (realMap a b v)*pi p a b=fullMap R _
  rw [←real_commutes R u,←real_commutes R v,←fullMap_pi R,map_add,map_mul]

theorem range_comp (R : Regular p a b) :
    LinearMap.range ((coefficientMap R).comp ((realLinear a b).prodMap (realLinear a b)))=
      LinearMap.range (fullLinear R) := by
  ext x
  constructor
  · rintro ⟨⟨u,v⟩,ex⟩
    exact ⟨_,(affine R u v).symm.trans ex⟩
  · rintro ⟨y,rfl⟩
    let u := coordinate (gen a b) (zMap a b p) y 0
    let v := coordinate (gen a b) (zMap a b p) y 1
    exact ⟨(u,v),(affine R u v).trans
      (congrArg (fullLinear R) (coordinateExpand (gen a b) (zMap a b p) y))⟩

def overIndex (R : Regular p a b) : ℕ :=
  LPPLinearIndexTower.index (coefficientMap R)

theorem over_pos (R : Regular p a b) :
    0<overIndex R := by
  let U := wholeBasis (TraceOrder a b) (finrankTrace a b)
  let V := (U.prod U).reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  let W := wholeBasis (QuarticField p a b) (finrankQuartic p a b)
  exact LPPLinearIndexTower.index_pos V W (coefficientMap R) (coefficient_inj R)

theorem total_index (R : Regular p a b) :
    fullIndex R=overIndex R*realIndex a b R.regular^2 := by
  let U := basis a b
  let V := wholeBasis (TraceOrder a b) (finrankTrace a b)
  let W := wholeBasis (QuarticField p a b) (finrankQuartic p a b)
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let f := (realLinear a b).prodMap (realLinear a b)
  let g := coefficientMap R
  have inj : Function.Injective f := by
    intro x y eq
    exact Prod.ext (realLinear_inj (congrArg Prod.fst eq)) (realLinear_inj (congrArg Prod.snd eq))
  have comp := LPPLinearIndexTower.comp ((U.prod U).reindex e) ((V.prod V).reindex e) W
    f g inj (coefficient_inj R)
  have eq : LPPLinearIndexTower.index (g.comp f)=fullIndex R := by
    unfold LPPLinearIndexTower.index
    rw [range_comp]
    rfl
  rw [eq] at comp
  change fullIndex R=overIndex R*realIndex a b R.regular^2
  rw [comp,LPPLinearIndexTower.prod,pow_two]
  rfl

end Relative
end LPPCMCoefficients

set_option linter.hashCommand false in
#print axioms LPPCMCoefficients.total_index
set_option linter.hashCommand false in
#print axioms LPPCMCoefficients.range_comp
