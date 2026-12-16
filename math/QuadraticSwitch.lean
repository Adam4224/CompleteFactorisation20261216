module

public import Mathlib.RingTheory.ClassGroup
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The sign-changing ideal is invertible in the actual
quadratic order, including nonmaximal orders. Its square in the Picard
group, and its real-part evaluation modulo the input, are explicit. -/
noncomputable section
namespace QuadraticSwitch
open scoped nonZeroDivisors

def negativeDomain {d : ℤ} (hd : d<0) : IsDomain (Zsqrtd d) := by
  letI : NoZeroDivisors (Zsqrtd d) := ⟨fun {x y} h => by
    have n : x.norm*y.norm=0 := by rw [←Zsqrtd.norm_mul,h,Zsqrtd.norm_zero]
    exact (mul_eq_zero.mp n).imp ((Zsqrtd.norm_eq_zero_iff hd x).mp) ((Zsqrtd.norm_eq_zero_iff hd y).mp)⟩
  exact NoZeroDivisors.to_isDomain _

theorem units {d : ℤ} (hd : d≤ -2) (x : Zsqrtd d) (unit : IsUnit x) :
    x=1 ∨ x= -1 := by
  have n := (Zsqrtd.norm_eq_one_iff' (by omega : d≤0) x).mpr unit
  rw [Zsqrtd.norm_def] at n
  have im : x.im=0 := by
    by_contra ne
    have pos : (0:ℤ)<x.im^2 := sq_pos_of_ne_zero ne
    have a : (1:ℤ)≤x.im^2 := by omega
    have b := mul_le_mul_of_nonneg_right hd (sq_nonneg x.im)
    nlinarith only [n,a,b,sq_nonneg x.re]
  simp only [im,mul_zero,sub_zero] at n
  have rt : x.re=1 ∨ x.re= -1 := by
    have z : (x.re-1)*(x.re+1)=0 := by nlinarith only [n]
    rcases mul_eq_zero.mp z with h|h <;> omega
  rcases rt with a|a
  · exact Or.inl (Zsqrtd.ext a im)
  · exact Or.inr (Zsqrtd.ext (by simpa using a) (by simpa using im))

abbrev Order (u v : ℤ) := Zsqrtd (-3*u*v)
def P (u v : ℤ) : Order u v := ⟨u,1⟩
def Q (u v : ℤ) : Order u v := ⟨-3*v,1⟩
def g (u v : ℤ) : Order u v := ⟨u-3*v,2⟩
def U (u v : ℤ) : Ideal (Order u v) := Ideal.span {P u v} ⊔ Ideal.span {Q u v}

theorem products (u v : ℤ) :
    P u v*P u v=u*g u v ∧ P u v*Q u v=Zsqrtd.sqrtd*g u v ∧ Q u v*Q u v=(-3*v:ℤ)*g u v := by
  refine ⟨?_,?_,?_⟩ <;> apply Zsqrtd.ext <;>
    simp only [P,Q,g,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_sqrtd,Zsqrtd.im_sqrtd,
      Zsqrtd.re_intCast,Zsqrtd.im_intCast] <;> ring

theorem generatorNonzero (u v : ℤ) : g u v≠0 := by
  intro h
  have := congrArg Zsqrtd.im h
  change (2:ℤ)=0 at this
  omega

theorem square (u v s t : ℤ) (bez : s*u+t*(-3*v)=1) :
    U u v^2=Ideal.span {g u v} := by
  let p := P u v
  let q := Q u v
  let z := g u v
  let i := U u v
  obtain ⟨aa,ab,bb⟩ := products u v
  change p*p=(u:Order u v)*z at aa
  change p*q=Zsqrtd.sqrtd*z at ab
  change q*q=((-3*v:ℤ):Order u v)*z at bb
  apply le_antisymm
  · rw [pow_two,U,Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
    simp only [Ideal.span_singleton_mul_span_singleton,sup_le_iff,Ideal.span_singleton_le_span_singleton]
    change (z∣p*p ∧ z∣p*q) ∧ z∣q*p ∧ z∣q*q
    exact ⟨⟨⟨_,aa.trans (mul_comm _ _)⟩,⟨_,ab.trans (mul_comm _ _)⟩⟩,
      ⟨_,(mul_comm q p).trans (ab.trans (mul_comm _ _))⟩,⟨_,bb.trans (mul_comm _ _)⟩⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have pm : p∈i := (le_sup_left : Ideal.span {p} ≤ i) (Ideal.subset_span (Set.mem_singleton p))
    have qm : q∈i := (le_sup_right : Ideal.span {q} ≤ i) (Ideal.subset_span (Set.mem_singleton q))
    have ap := Ideal.mul_mem_mul pm pm
    have bp := Ideal.mul_mem_mul qm qm
    rw [aa] at ap;rw [bb] at bp
    have integer : (s:Order u v)*(u:Order u v)+(t:Order u v)*((-3*v:ℤ):Order u v)=1 := by
      exact_mod_cast bez
    have eq : (s:Order u v)*((u:Order u v)*z)+(t:Order u v)*(((-3*v:ℤ):Order u v)*z)=z := by
      rw [←mul_assoc,←mul_assoc,←add_mul,integer,one_mul]
    rw [pow_two]
    change z∈i*i
    rw [←eq]
    exact (i*i).add_mem ((i*i).mul_mem_left (s:Order u v) ap) ((i*i).mul_mem_left (t:Order u v) bp)

theorem classOfSquare {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) (a : R)
    (an : a≠0) (squareI : I^2=Ideal.span {a}) :
    ∃V : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      (V:FractionalIdeal R⁰ (FractionRing R))=↑I ∧ (ClassGroup.mk (FractionRing R) V)^2=1 := by
  let K := FractionRing R
  let A := FractionalIdeal R⁰ K
  let f : A := I
  have asq : f^2=((Ideal.span {a}:Ideal R):A) := by
    rw [←squareI];exact (FractionalIdeal.coeIdeal_pow R⁰ K I 2).symm
  let x := algebraMap R K a
  have xn : x≠0 := fun h => an ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  let k : Kˣ := Units.mk0 x xn
  have invertible : IsUnit (f^2) := by
    rw [asq,FractionalIdeal.coeIdeal_span_singleton]
    exact (coe_toPrincipalIdeal (R := R) k) ▸ (toPrincipalIdeal R K k).isUnit
  let h := (isUnit_pow_iff (by decide : 2≠0)).mp invertible
  refine ⟨h.unit,h.unit_spec,?_⟩
  rw [←map_pow]
  apply (ClassGroup.mk_eq_one_of_coe_ideal (I' := I^2) (by
    rw [Units.val_pow_eq_pow_val,h.unit_spec];exact (FractionalIdeal.coeIdeal_pow R⁰ K I 2).symm)).mpr
  exact ⟨a,an,squareI⟩

/-- The construction takes place before passing to integral closure. -/
theorem switchClass (u v s t : ℤ) (up : 0<u) (vp : 0<v) (bez : s*u+t*(-3*v)=1) :
    letI : IsDomain (Order u v) := negativeDomain (by nlinarith only [mul_pos up vp])
    ∃V : (FractionalIdeal (Order u v)⁰ (FractionRing (Order u v)))ˣ,
      (V:FractionalIdeal (Order u v)⁰ (FractionRing (Order u v)))=↑(U u v) ∧
        (ClassGroup.mk (FractionRing (Order u v)) V)^2=1 := by
  letI : IsDomain (Order u v) := negativeDomain (by nlinarith only [mul_pos up vp])
  exact classOfSquare (U u v) (g u v) (generatorNonzero u v) (square u v s t bez)

def eval (N : ℕ) : Zsqrtd (-3*(N:ℤ))→+*ZMod N :=
  Zsqrtd.lift ⟨0,by simp⟩

theorem realEval (N : ℕ) (z : Zsqrtd (-3*(N:ℤ))) : eval N z=(z.re:ZMod N) := by
  simp [eval,Zsqrtd.lift_apply_apply]

theorem normEval (N : ℕ) (z : Zsqrtd (-3*(N:ℤ))) :
    (z.norm:ZMod N)=(eval N z)^2 := by
  rw [realEval,Zsqrtd.norm_def];push_cast;simp [pow_two]

end QuadraticSwitch
#print axioms QuadraticSwitch.units
#print axioms QuadraticSwitch.square
#print axioms QuadraticSwitch.switchClass
#print axioms QuadraticSwitch.normEval
