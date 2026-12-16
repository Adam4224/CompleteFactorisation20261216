module

public import PrivateLocalization

@[expose] public section

/-! Astra 6.2. The action of an actual invertible ramified ideal on a
private root. Reduction multipliers may be chosen independently at the two
endpoints. The norm factor is the quotient cardinality of the switching ideal. -/
noncomputable section
namespace RamifiedTranslation
open QuadraticSwitch PrivateLocalization
open scoped nonZeroDivisors
abbrev R (u v : ℕ) := Order (u:ℤ) (v:ℤ)
abbrev A (u v : ℕ) := ZMod (u*v)

def eval (u v : ℕ) : R u v→+*A u v :=
  Zsqrtd.lift ⟨0,by
    have h : (u:A u v)*(v:A u v)=0 := by simpa only [Nat.cast_mul] using (ZMod.natCast_self (u*v))
    push_cast
    simp only [zero_mul];rw [mul_assoc,h,mul_zero]⟩

theorem realPart (u v : ℕ) (z : R u v) : eval u v z=(z.re:A u v) := by
  simp [eval,Zsqrtd.lift_apply_apply]

theorem indexCoprime {u v : ℕ} (cop : u.Coprime (3*v)) : (u+3*v).Coprime (u*v) :=
  (Nat.coprime_self_add_left.mpr cop.symm).mul_right ((Nat.coprime_add_mul_right_left u v 3).mpr
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left v 3) cop))

theorem bezout {u v : ℕ} (cop : u.Coprime (3*v)) :
    ∃s t : ℤ, s*(u:ℤ)+t*(-3*(v:ℤ))=1 := by
  obtain ⟨s,t,h⟩ := cop.isCoprime
  refine ⟨s,-t,?_⟩
  push_cast at h
  linear_combination h

def size (u v : ℕ) := Nat.card (R u v ⧸ U u v)
theorem indexEq (u v : ℕ) : size u v=u+3*v := QuadraticIdeals.switchIndex u v

theorem squareEval (u v : ℕ) : (eval u v (g u v))^2=((size u v:A u v))^2 := by
  have zero : (u:A u v)*(v:A u v)=0 := by simpa only [Nat.cast_mul] using (ZMod.natCast_self (u*v))
  rw [realPart,indexEq]
  change ((((u:ℤ)-3*(v:ℤ)):ℤ):A u v)^2=((u+3*v:ℕ):A u v)^2
  push_cast;linear_combination -12*zero

theorem indexUnit (u v : ℕ) (cop : u.Coprime (3*v)) : IsUnit (size u v:A u v) := by
  rw [indexEq];exact (ZMod.isUnit_iff_coprime _ _).mpr (indexCoprime cop)
theorem genUnit (u v : ℕ) (cop : u.Coprime (3*v)) : IsUnit (eval u v (g u v)) := by
  apply (isUnit_pow_iff (by decide : 2≠0)).mp
  rw [squareEval];exact (indexUnit u v cop).pow 2

def switchRatio (u v : ℕ) (cop : u.Coprime (3*v)) : (A u v)ˣ :=
  (indexUnit u v cop).unit / (genUnit u v cop).unit

theorem ratioProduct (u v : ℕ) (cop : u.Coprime (3*v)) :
    (switchRatio u v cop:A u v)*eval u v (g u v)=(size u v:A u v) := by
  let a := (indexUnit u v cop).unit
  let b := (genUnit u v cop).unit
  change ((a/b:(A u v)ˣ):A u v)*eval u v (g u v)=_
  rw [←show (b:A u v)=eval u v (g u v) from IsUnit.unit_spec _,←Units.val_mul,div_mul_cancel,
    show (a:A u v)=(size u v:A u v) from IsUnit.unit_spec _]

def modLeft (u v : ℕ) := ZMod.castHom (dvd_mul_right u v) (ZMod u)
def modRight (u v : ℕ) := ZMod.castHom (dvd_mul_left v u) (ZMod v)

theorem localSigns (u v : ℕ) (cop : u.Coprime (3*v)) :
    modLeft u v (switchRatio u v cop:A u v)= -1 ∧ modRight u v (switchRatio u v cop:A u v)=1 := by
  constructor
  · apply ((genUnit u v cop).map (modLeft u v)).mul_right_cancel
    rw [←map_mul,ratioProduct,indexEq,realPart]
    change modLeft u v ((u+3*v:ℕ):A u v)=(-1:ZMod u)*modLeft u v (((u:ℤ)-3*(v:ℤ):ℤ):A u v)
    push_cast;simp [ZMod.natCast_self]
  · apply ((genUnit u v cop).map (modRight u v)).mul_right_cancel
    rw [←map_mul,ratioProduct,indexEq,realPart]
    change modRight u v ((u+3*v:ℕ):A u v)=(1:ZMod v)*modRight u v (((u:ℤ)-3*(v:ℤ):ℤ):A u v)
    push_cast;simp [ZMod.natCast_self]

def root {u v : ℕ} (x : (Local (eval u v))ˣ) (n : ℕ) : A u v := observe (eval u v) x*(n:A u v)

theorem translate {u v : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime (3*v)) [Nontrivial (A u v)] :
    letI : IsDomain (R u v) := negativeDomain (by exact_mod_cast (show (-3:ℤ)*(u:ℤ)*(v:ℤ)<0 by
      have uu : (0:ℤ)<u := by exact_mod_cast up
      have vv : (0:ℤ)<v := by exact_mod_cast vp
      nlinarith only [mul_pos uu vv]))
    ∃V : FI (R u v), (V:FractionalIdeal (R u v)⁰ (FractionRing (R u v)))=↑(U u v) ∧
      (ClassGroup.mk (FractionRing (R u v)) V)^2=1 ∧ ∀(I T J : FI (R u v)) (x y : (Local (eval u v))ˣ) (n : ℕ),
        reduces (eval u v) I T J x → reduces (eval u v) I (T*V) J y →
        root y (n*size u v)=(switchRatio u v cop:A u v)*root x n ∨
        root y (n*size u v)= -((switchRatio u v cop:A u v)*root x n) := by
  have uu : (0:ℤ)<u := by exact_mod_cast up
  have vv : (0:ℤ)<v := by exact_mod_cast vp
  letI : IsDomain (R u v) := negativeDomain (by nlinarith only [mul_pos uu vv])
  obtain ⟨s,t,bez⟩ := bezout cop
  have hd : -3*(u:ℤ)*(v:ℤ)≤ -2 := by nlinarith only [show (1:ℤ)≤(u:ℤ)*(v:ℤ) by nlinarith only [mul_pos uu vv]]
  let e := eval u v
  let g₀ := g (u:ℤ) (v:ℤ)
  have gs := square (u:ℤ) (v:ℤ) s t bez
  obtain ⟨V,rep,order⟩ := classOfSquare (U u v) g₀ (generatorNonzero _ _) gs
  refine ⟨V,rep,order,?_⟩
  intro I T J x y n initial final
  let z := (IsLocalization.map_units (Local e) (⟨g₀,genUnit u v cop⟩ : denominators e)).unit
  have zz : V^2=principal e z := principalFromSquare e (U u v) V g₀ (genUnit u v cop) rep gs
  have first := switched e I T J V x z initial zz
  have signs := orderSigns hd e I (T*V) J first final
  have image : observe e (z:Local e)=e g₀ := by
    rw [show (z:Local e)=algebraMap (R u v) (Local e) g₀ from IsUnit.unit_spec _,observeIntegral]
  have obs : observe e ((x/z:(Local e)ˣ):Local e)*e g₀=observe e (x:Local e) := by
    rw [←image,←map_mul,←Units.val_mul,div_mul_cancel]
  have ratio := ratioProduct u v cop
  have result : observe e ((x/z:(Local e)ˣ):Local e)*((n*size u v:ℕ):A u v)=
      (switchRatio u v cop:A u v)*root x n := by
    apply (genUnit u v cop).mul_right_cancel
    dsimp only [root]
    rw [Nat.cast_mul]
    change _*e g₀=_*e g₀
    calc
      _ = (observe e ((x/z:(Local e)ˣ):Local e)*e g₀)*(n:A u v)*(size u v:A u v) := by ring
      _ = _ := by rw [obs,←ratio];ring
  rcases signs with a|a
  · exact Or.inl (by unfold root;rw [a];exact result)
  · exact Or.inr (by unfold root;rw [a,neg_mul];exact congrArg Neg.neg result)

end RamifiedTranslation
#print axioms RamifiedTranslation.localSigns
#print axioms RamifiedTranslation.translate
