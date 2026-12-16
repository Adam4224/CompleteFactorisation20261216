module

public import QuadraticIdeals

@[expose] public section

/-! Astra 6.2. Evaluate reduction multipliers using exactly the denominators
which are units modulo N. This localization embeds in the fraction field.
Equality of proper-ideal endpoints leaves only a global unit. -/
noncomputable section
namespace PrivateLocalization
open scoped nonZeroDivisors

variable {R A : Type*} [CommRing R] [CommRing A]

def denominators (e : R→+*A) : Submonoid R where
  carrier := {a | IsUnit (e a)}
  one_mem' := by simp
  mul_mem' := fun hx hy => by rw [Set.mem_setOf_eq,map_mul];exact hx.mul hy

abbrev Local (e : R→+*A) := Localization (denominators e)
def observe (e : R→+*A) : Local e→+*A :=
  IsLocalization.lift (g := e) (fun v : denominators e => v.property)

@[simp] theorem observeIntegral (e : R→+*A) (x : R) :
    observe e ((algebraMap R (Local e)) x)=e x := IsLocalization.lift_eq _ x

section Domain
variable [IsDomain R] [Nontrivial A]

theorem denominatorNZ (e : R→+*A) (v : denominators e) : v.val≠0 :=
  fun h => (v.property : IsUnit (e v.val)).ne_zero (h ▸ map_zero _)
def mapsToField (e : R→+*A) (v : denominators e) :
    IsUnit ((algebraMap R (FractionRing R)) v.val) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (denominatorNZ e v))
def fraction (e : R→+*A) : Local e→+*FractionRing R := IsLocalization.lift (mapsToField e)

@[simp] theorem fractionIntegral (e : R→+*A) (r : R) :
    fraction e ((algebraMap R (Local e)) r)=algebraMap R (FractionRing R) r := IsLocalization.lift_eq _ r

theorem fractionInjective (e : R→+*A) : Function.Injective (fraction e) := by
  apply (IsLocalization.lift_injective_iff (mapsToField e)).mpr
  have sub : denominators e≤nonZeroDivisors R := fun a ha => mem_nonZeroDivisors_of_ne_zero (denominatorNZ e ⟨a,ha⟩)
  intro x y
  rw [(IsLocalization.injective (Local e) sub).eq_iff,(IsFractionRing.injective R (FractionRing R)).eq_iff]

abbrev FI (R : Type*) [CommRing R] [IsDomain R] := (FractionalIdeal R⁰ (FractionRing R))ˣ
def principal (e : R→+*A) : (Local e)ˣ→*FI R :=
  (toPrincipalIdeal R (FractionRing R)).comp (Units.map (fraction e).toMonoidHom)

theorem principalVal (e : R→+*A) (z : (Local e)ˣ) :
    (principal e z : FractionalIdeal R⁰ (FractionRing R))=
    FractionalIdeal.spanSingleton R⁰ (fraction e z) := coe_toPrincipalIdeal _

theorem equalPrincipal (e : R→+*A) {x y : (Local e)ˣ} (same : principal e x=principal e y) :
    ∃u : Rˣ,algebraMap R (Local e) (u:R)*(x:Local e)=y := by
  have val := congrArg (fun t : FI R => (t:FractionalIdeal R⁰ (FractionRing R))) same
  simp only [principalVal] at val
  obtain ⟨u,h⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp val
  refine ⟨u,fractionInjective e ?_⟩
  rw [map_mul,fractionIntegral]
  change (u:R) • (fraction e (x:Local e))=fraction e (y:Local e) at h
  simpa only [Algebra.smul_def] using h

def reduces (e : R→+*A) (I T J : FI R) (x : (Local e)ˣ) := principal e x*(I*T^2)=J

theorem sameEndpoint (e : R→+*A) (I T J : FI R) {x y : (Local e)ˣ}
    (left : reduces e I T J x) (right : reduces e I T J y) :
    ∃u : Rˣ,algebraMap R (Local e) (u:R)*(x:Local e)=y :=
  equalPrincipal e (mul_right_cancel (left.trans right.symm))

theorem switched (e : R→+*A) (I T J V : FI R) (x g : (Local e)ˣ)
    (start : reduces e I T J x) (square : V^2=principal e g) :
    reduces e I (T*V) J (x/g) := by
  unfold reduces at start ⊢
  rw [map_div,mul_pow,square,←start,div_eq_mul_inv]
  calc
    _ = (principal e g)⁻¹*(principal e g)*(principal e x*(I*T^2)) := by ac_rfl
    _ = _ := by simp

theorem principalFromSquare (e : R→+*A) (I : Ideal R) (V : FI R) (a : R)
    (unit : IsUnit (e a)) (repr : (V:FractionalIdeal R⁰ (FractionRing R))=↑I)
    (sq : I^2=Ideal.span {a}) :
    let z := (IsLocalization.map_units (Local e) (⟨a,unit⟩ : denominators e)).unit
    V^2=principal e z := by
  intro z
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,repr,←FractionalIdeal.coeIdeal_pow,sq,FractionalIdeal.coeIdeal_span_singleton,
    principalVal,show (z:Local e)=algebraMap R (Local e) a from IsUnit.unit_spec _,fractionIntegral]

end Domain

theorem observeTransform (e : R→+*A) (j : R→+*R) (invariant : e.comp j=e) :
    let preserved : denominators e≤(denominators e).comap j := fun x hx => by
      change IsUnit (e (j x));rwa [show e (j x)=e x from DFunLike.congr_fun invariant x]
    let J : Local e→+*Local e := IsLocalization.map (Local e) j preserved
    (observe e).comp J=observe e := by
  intro preserved J
  apply IsLocalization.ringHom_ext (denominators e)
  rw [RingHom.comp_assoc,show J.comp (algebraMap R (Local e))=(algebraMap R (Local e)).comp j
    from IsLocalization.map_comp preserved,←RingHom.comp_assoc]
  have integral : (observe e).comp (algebraMap R (Local e)) = e :=
    RingHom.ext (observeIntegral e)
  rw [integral, invariant]

theorem normTransform (e : R→+*A) (j : R→+*R) (invariant : e.comp j=e) (x : Local e) :
    let preserved : denominators e≤(denominators e).comap j := fun a ha => by
      change IsUnit (e (j a));rwa [show e (j a)=e a from DFunLike.congr_fun invariant a]
    let J : Local e→+*Local e := IsLocalization.map (Local e) j preserved
    observe e (x*J x)=(observe e x)^2 := by
  intro _ J
  rw [map_mul,pow_two]
  exact congrArg (observe e x*·) (DFunLike.congr_fun (observeTransform e j invariant) x)

theorem orderSigns {d : ℤ} [IsDomain (Zsqrtd d)] [Nontrivial A] (hd : d≤ -2)
    (e : Zsqrtd d→+*A) (I T J : FI (Zsqrtd d)) {x y : (Local e)ˣ}
    (left : reduces e I T J x) (right : reduces e I T J y) :
    observe e y=observe e x ∨ observe e y= -(observe e x) := by
  obtain ⟨u,eq⟩ := sameEndpoint e I T J left right
  have h := congrArg (observe e) eq
  rw [map_mul,observeIntegral] at h
  rcases QuadraticSwitch.units hd u u.isUnit with uf|uf
  · exact Or.inl (by simpa [uf] using h.symm)
  · exact Or.inr (by simpa [uf] using h.symm)

end PrivateLocalization
#print axioms PrivateLocalization.fractionInjective
#print axioms PrivateLocalization.sameEndpoint
#print axioms PrivateLocalization.switched
#print axioms PrivateLocalization.normTransform
#print axioms PrivateLocalization.orderSigns
