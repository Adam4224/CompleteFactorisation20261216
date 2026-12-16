module

public import QuadraticSwitch

@[expose] public section

/-! Astra 6.2. Integral representatives in the nonmaximal quadratic
order. Their actual quotient cardinality is the leading coefficient.
Multiplication by the conjugate gives the principal norm ideal. -/
noncomputable section
namespace QuadraticIdeals
open scoped nonZeroDivisors

def shift (d r : ℤ) : Zsqrtd d := ⟨r,1⟩
def repr (d : ℤ) (a : ℕ) (r : ℤ) : Ideal (Zsqrtd d) :=
  Ideal.span {(a:Zsqrtd d)} ⊔ Ideal.span {shift d r}
def conjugate (d : ℤ) (a : ℕ) (r : ℤ) : Ideal (Zsqrtd d) :=
  Ideal.span {(a:Zsqrtd d)} ⊔ Ideal.span {star (shift d r)}

def residue (d : ℤ) (a : ℕ) (r : ℤ) (valid : (a:ℤ)∣r^2-d) : Zsqrtd d→+*ZMod a :=
  Zsqrtd.lift ⟨-(r:ZMod a),by
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr valid
    push_cast at eq
    rw [neg_mul_neg,←pow_two];exact sub_eq_zero.mp eq⟩

theorem residueAt (d : ℤ) (a : ℕ) (r : ℤ) (valid : (a:ℤ)∣r^2-d) (z : Zsqrtd d) :
    residue d a r valid z=((z.re-r*z.im:ℤ):ZMod a) := by
  rw [residue,Zsqrtd.lift_apply_apply];push_cast;ring

theorem coordinates (d : ℤ) (a : ℕ) (r : ℤ) (valid : (a:ℤ)∣r^2-d) (z : Zsqrtd d) :
    z∈repr d a r ↔ (a:ℤ)∣z.re-r*z.im := by
  let j := repr d a r
  let φ := residue d a r valid
  have mem (x : Zsqrtd d) : x∈RingHom.ker φ ↔ (a:ℤ)∣x.re-r*x.im := by
    rw [RingHom.mem_ker,residueAt,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have am : (a:Zsqrtd d)∈j :=
    (le_sup_left : Ideal.span {(a:Zsqrtd d)}≤j) (Ideal.subset_span (Set.mem_singleton _))
  have rm : shift d r∈j :=
    (le_sup_right : Ideal.span {shift d r}≤j) (Ideal.subset_span (Set.mem_singleton _))
  constructor
  · intro hz
    have sub : j≤RingHom.ker φ := by
      apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr <;> apply (mem _).mpr
      · simp
      · simp [shift]
    exact (mem z).mp (sub hz)
  · rintro ⟨k,hk⟩
    have eq : z=(k:Zsqrtd d)*(a:Zsqrtd d)+(z.im:Zsqrtd d)*shift d r := by
      apply Zsqrtd.ext <;> simp [shift]
      linarith only [hk]
    rw [eq]
    exact j.add_mem (j.mul_mem_left _ am) (j.mul_mem_left _ rm)

theorem index (d : ℤ) (a : ℕ) (r : ℤ) (valid : (a:ℤ)∣r^2-d) :
    Nat.card (Zsqrtd d ⧸ repr d a r)=a := by
  let φ := residue d a r valid
  have ker : repr d a r=RingHom.ker φ := by
    ext z;rw [coordinates d a r valid,RingHom.mem_ker,residueAt,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have onto : Function.Surjective φ := fun x => by
    obtain ⟨s,h⟩ := (ZMod.intCast_surjective (n := a)) x
    exact ⟨(s:Zsqrtd d),(map_intCast φ s).trans h⟩
  exact (Nat.card_congr ((Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective onto)).toEquiv).trans
    (Nat.card_zmod a)

theorem product (d : ℤ) (a : ℕ) (r c i j k : ℤ) (disc : (a:ℤ)*c=r^2-d)
    (primitive : i*(a:ℤ)+j*(2*r)+k*c=1) :
    repr d a r*conjugate d a r=Ideal.span {(a:Zsqrtd d)} := by
  let R := Zsqrtd d
  let A : R := a
  let x := shift d r
  let y := star x
  let I := repr d a r
  let J := conjugate d a r
  have pair : x*y=A*(c:R) := by
    apply Zsqrtd.ext
    · change r*r+d*1*(-1)=(a:ℤ)*c+d*0*0
      nlinarith only [disc]
    · change r*(-1)+1*r=(a:ℤ)*0+0*c
      ring
  have sum : x+y=((2*r:ℤ):R) := by
    apply Zsqrtd.ext
    · change r+r=2*r;ring
    · rfl
  have p₁ : A∈I := (le_sup_left : Ideal.span {A}≤I) (Ideal.subset_span (Set.mem_singleton _))
  have p₂ : A∈J := (le_sup_left : Ideal.span {A}≤J) (Ideal.subset_span (Set.mem_singleton _))
  have p₃ : x∈I := (le_sup_right : Ideal.span {x}≤I) (Ideal.subset_span (Set.mem_singleton _))
  have p₄ : y∈J := (le_sup_right : Ideal.span {y}≤J) (Ideal.subset_span (Set.mem_singleton _))
  apply le_antisymm
  · rw [repr,conjugate,Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
    simp only [Ideal.span_singleton_mul_span_singleton,sup_le_iff,Ideal.span_singleton_le_span_singleton]
    exact ⟨⟨dvd_mul_right A A,dvd_mul_right A y⟩,dvd_mul_left A x,⟨_,pair⟩⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have aa := Ideal.mul_mem_mul p₁ p₂
    have ac := Ideal.mul_mem_mul p₃ p₄
    rw [pair] at ac
    have ar : A*((2*r:ℤ):R)∈I*J := by
      rw [←sum,mul_add,mul_comm A x]
      exact (I*J).add_mem (Ideal.mul_mem_mul p₃ p₂) (Ideal.mul_mem_mul p₁ p₄)
    have bez : (i:R)*A+(j:R)*((2*r:ℤ):R)+(k:R)*(c:R)=1 := by
      dsimp only [A];exact_mod_cast primitive
    have eq : (i:R)*(A*A)+(j:R)*(A*((2*r:ℤ):R))+(k:R)*(A*(c:R))=A := by
      linear_combination A*bez
    change A∈I*J
    rw [←eq]
    exact (I*J).add_mem ((I*J).add_mem ((I*J).mul_mem_left _ aa) ((I*J).mul_mem_left _ ar))
      ((I*J).mul_mem_left _ ac)

theorem unitsOfProduct {R : Type*} [CommRing R] [IsDomain R] (I J : Ideal R) (a : R) (nz : a≠0)
    (pr : I*J=Ideal.span {a}) :
    IsUnit (I:FractionalIdeal R⁰ (FractionRing R)) ∧ IsUnit (J:FractionalIdeal R⁰ (FractionRing R)) := by
  let K := FractionRing R
  let A := FractionalIdeal R⁰ K
  let v : K := algebraMap R K a
  have vn : v≠0 := fun h => nz ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  let u := Units.mk0 v vn
  have both : IsUnit ((I:A)*(J:A)) := by
    rw [←FractionalIdeal.coeIdeal_mul,pr,FractionalIdeal.coeIdeal_span_singleton]
    exact (coe_toPrincipalIdeal (R := R) u) ▸ (toPrincipalIdeal R K u).isUnit
  exact ⟨isUnit_of_mul_isUnit_left both,isUnit_of_mul_isUnit_left (mul_comm (I:A) (J:A) ▸ both)⟩

theorem switchRepr (u v : ℕ) :
    QuadraticSwitch.U (u:ℤ) (v:ℤ)=repr (-3*(u:ℤ)*(v:ℤ)) (u+3*v) (u:ℤ) := by
  let R := QuadraticSwitch.Order (u:ℤ) (v:ℤ)
  let m : R := (u+3*v:ℕ)
  let p := QuadraticSwitch.P (u:ℤ) (v:ℤ)
  let q := QuadraticSwitch.Q (u:ℤ) (v:ℤ)
  have diff : p-q=m := by
    apply Zsqrtd.ext
    · change (u:ℤ)-(-3*(v:ℤ))=((u+3*v:ℕ):ℤ);push_cast;ring
    · rfl
  change (Ideal.span {p} ⊔ Ideal.span {q}:Ideal R)=Ideal.span {m} ⊔ Ideal.span {p}
  apply le_antisymm <;> apply sup_le
  · exact le_sup_right
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have pm := (le_sup_right : Ideal.span {p}≤Ideal.span {m} ⊔ Ideal.span {p}) (Ideal.subset_span (Set.mem_singleton _))
    have mm := (le_sup_left : Ideal.span {m}≤Ideal.span {m} ⊔ Ideal.span {p}) (Ideal.subset_span (Set.mem_singleton _))
    exact (show p-m=q by rw [←diff];abel) ▸ (Ideal.span {m} ⊔ Ideal.span {p}).sub_mem pm mm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [←diff]
    exact (Ideal.span {p} ⊔ Ideal.span {q}).sub_mem ((le_sup_left : Ideal.span {p}≤Ideal.span {p} ⊔ Ideal.span {q}) (Ideal.subset_span (Set.mem_singleton p)))
      ((le_sup_right : Ideal.span {q}≤Ideal.span {p} ⊔ Ideal.span {q}) (Ideal.subset_span (Set.mem_singleton q)))
  · exact le_sup_left

theorem switchIndex (u v : ℕ) :
    Nat.card (QuadraticSwitch.Order (u:ℤ) (v:ℤ) ⧸ QuadraticSwitch.U u v)=u+3*v := by
  rw [switchRepr];apply index
  exact ⟨(u:ℤ),by push_cast;ring⟩

end QuadraticIdeals
#print axioms QuadraticIdeals.coordinates
#print axioms QuadraticIdeals.index
#print axioms QuadraticIdeals.product
#print axioms QuadraticIdeals.unitsOfProduct
#print axioms QuadraticIdeals.switchIndex
