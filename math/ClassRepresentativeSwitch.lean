module

public import PrivateRepresentative

@[expose] public section

/-! Astra 6.2. The ramified switch on arbitrary independently reduced
representatives of the translated class. The two local signs and the effect
on the actual modular roots are returned together. -/
noncomputable section
namespace ClassRepresentativeSwitch
open QuadraticSwitch PrivateLocalization RamifiedTranslation PrivateRepresentative PrivateIdealNorm
open scoped nonZeroDivisors

theorem switchedClass {u v : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime (3*v)) [Nontrivial (A u v)] :
    letI : IsDomain (R u v) := negativeDomain (by
      have uu : (0:ℤ)<u := by exact_mod_cast up
      have vv : (0:ℤ)<v := by exact_mod_cast vp
      nlinarith only [mul_pos uu vv])
    ∃V : FI (R u v), (V:frac (R u v))=↑(U u v) ∧ (ClassGroup.mk (FractionRing (R u v)) V)^2=1 ∧
      modLeft u v (switchRatio u v cop:A u v)= -1 ∧ modRight u v (switchRatio u v cop:A u v)=1 ∧
      ∀(I T S J : FI (R u v)) (D D' : Ideal (R u v)) (n m : ℕ)
        (x y : (Local (RamifiedTranslation.eval u v))ˣ),
      (T:frac (R u v))=↑D → (S:frac (R u v))=↑D' → witness D n → witness D' m →
      IsUnit (n:A u v) → IsUnit (m:A u v) → ClassGroup.mk (FractionRing (R u v)) (T*V)=ClassGroup.mk (FractionRing (R u v)) S →
      reduces (RamifiedTranslation.eval u v) I T J x → reduces (RamifiedTranslation.eval u v) I S J y →
      root y m=(switchRatio u v cop:A u v)*root x n ∨ root y m= -((switchRatio u v cop:A u v)*root x n) := by
  have uu : (0:ℤ)<u := by exact_mod_cast up
  have vv : (0:ℤ)<v := by exact_mod_cast vp
  letI : IsDomain (R u v) := negativeDomain (by nlinarith only [mul_pos uu vv])
  obtain ⟨V,Vrep,order,move⟩ := translate up vp cop
  obtain ⟨leftSign,rightSign⟩ := localSigns u v cop
  refine ⟨V,Vrep,order,leftSign,rightSign,?_⟩
  intro I T S J D D' n m x y rep rep' norm norm' nz mz same initial final
  let e := RamifiedTranslation.eval u v
  have rem : (↑(T*V):frac (R u v))=↑(D*U u v) := by
    rw [Units.val_mul,rep,Vrep,FractionalIdeal.coeIdeal_mul]
  have scaled : witness (D*U u v) ((n*size u v:ℕ):ℤ) := by
    rw [Nat.cast_mul];exact multiply norm (switchWitness cop)
  have nsz : IsUnit ((n*size u v:ℕ):A u v) := by
    rw [Nat.cast_mul];exact nz.mul (indexUnit u v cop)
  obtain ⟨l,sameRep,scale⟩ := localOfClass rem rep' scaled norm' nsz mz same
  obtain ⟨s,t,bez⟩ := bezout cop
  let g₀ := g (u:ℤ) (v:ℤ)
  let z := integralUnit e g₀ (genUnit u v cop)
  have sq : V^2=principal e z := principalFromSquare e (U u v) V g₀ (genUnit u v cop) Vrep
    (square (u:ℤ) (v:ℤ) s t bez)
  have red := switched e I T J V x z initial sq
  have clean := move I T J x (x/z) n initial red
  have hs : -3*(u:ℤ)*(v:ℤ)≤ -2 := by
    have : (1:ℤ)≤(u:ℤ)*(v:ℤ) := by nlinarith only [mul_pos uu vv]
    nlinarith only [this]
  have rel := independent hs (x/z) y l red final sameRep scale
  rcases rel with a|a <;> rcases clean with b|b
  · exact Or.inl (a.trans b)
  · exact Or.inr (a.trans b)
  · exact Or.inr (a.trans (congrArg Neg.neg b))
  · exact Or.inl (by rw [a,b,neg_neg])

end ClassRepresentativeSwitch
#print axioms ClassRepresentativeSwitch.switchedClass
