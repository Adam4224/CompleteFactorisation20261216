module

public import EllipticQuotientTorsion
public import Mathlib.GroupTheory.Index

@[expose] public section

/-! Astra 6.2. A physical separable quotient preserves the actual
finite-field point count. The proof compares two finite fibres and
needs surjectivity of the Frobenius difference only onto the quotient
kernel, where the prescribed ordinary torsion lifts suffice. -/
noncomputable section
namespace EllipticQuotientOrder
open EllipticLocalLatticeGlue EllipticPrimeLocalBasis EllipticQuotientTorsion
open EllipticFrobeniusForms GuardedEllipticArithmetic
open scoped Classical WeierstrassCurve.Affine Matrix
set_option autoImplicit false
set_option maxHeartbeats 7300000
set_option maxRecDepth 14000

private theorem cardSurjection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (onto : Function.Surjective f) :
    Nat.card f.ker*Nat.card B=Nat.card A := by
  rw [←Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f onto).toEquiv]
  exact f.ker.card_mul_index

/-- Compare the two projections from the same preimage of the
fixed-point kernel. Both are surjective. -/
theorem fixedCard {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (dA : A →+ A) (dB : B →+ B) (onto : Function.Surjective f)
    (commutes : ∀ x, f (dA x)=dB (f x)) (liftKernel : f.ker≤dA.range)
    [Finite f.ker] : Nat.card dA.ker=Nat.card dB.ker := by
  let S := f.ker.comap dA
  let toG : S →+ f.ker :=
    (dA.comp S.subtype).codRestrict f.ker (fun x => x.2)
  let toB : S →+ dB.ker :=
    (f.comp S.subtype).codRestrict dB.ker (fun x => by
      change dB (f x.1)=0
      rw [←commutes]
      exact x.2)
  have ontoG : Function.Surjective toG := by
    intro g
    obtain ⟨x,hx⟩ := liftKernel g.2
    have mem : x∈S := by
      change f (dA x)=0
      rw [hx]
      exact g.2
    exact ⟨⟨x,mem⟩,Subtype.ext hx⟩
  have ontoB : Function.Surjective toB := by
    intro y
    obtain ⟨x,hx⟩ := onto y.1
    have mem : x∈S := by
      change f (dA x)=0
      rw [commutes,hx]
      exact y.2
    exact ⟨⟨x,mem⟩,Subtype.ext hx⟩
  let K1 : toG.ker ≃ dA.ker :=
    { toFun := fun x => ⟨x.1.1,congrArg Subtype.val x.2⟩
      invFun := fun y => ⟨⟨y.1,by change f (dA y.1)=0; rw [show dA y.1=0 from y.2,map_zero]⟩,
        Subtype.ext y.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  let K2 : toB.ker ≃ f.ker :=
    { toFun := fun x => ⟨x.1.1,congrArg Subtype.val x.2⟩
      invFun := fun y => ⟨⟨y.1,by change f (dA y.1)=0; rw [commutes,show f y.1=0 from y.2,map_zero]⟩,
        Subtype.ext y.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have Acount := cardSurjection toG ontoG
  have Bcount := cardSurjection toB ontoB
  rw [Nat.card_congr K1] at Acount
  rw [Nat.card_congr K2] at Bcount
  have he : Nat.card dA.ker*Nat.card f.ker=Nat.card dB.ker*Nat.card f.ker :=
    Acount.trans (Bcount.symm.trans (Nat.mul_comm _ _))
  letI : Nonempty f.ker := ⟨⟨0,map_zero f⟩⟩
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he

def diffModel (p t : ℤ) : MatrixTwo := ⟨1,p,-1,1-t⟩

lemma diffModel_exact (p t : ℤ) :
    rational (diffModel p t)=1-rational (companion p t) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (1:ℚ)=1-0
    norm_num
  · change (p:ℚ)=0-(-(p:ℚ))
    ring
  · change (-1:ℚ)=0-1
    norm_num
  · change ((1-t:ℤ):ℚ)=1-(t:ℚ)
    push_cast
    rfl

lemma diffDet (p t : ℤ) : det (diffModel p t)=p+1-t := by
  unfold diffModel det
  ring

theorem modelRange {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    {a b : ZMod p} (t : ℤ) (nonzero : (p:ℤ)+1-t≠0)
    (L : Coords →+ (EllipticFrobeniusGroup.baseChanged K a b).toAffine.Point)
    (frobenius : ∀ v : Coords,
      L (rational (companion p t) *ᵥ v)=EllipticFrobeniusGroup.frob K a b (L v)) :
    L.range≤(EllipticFrobeniusGroup.difference K a b).range := by
  rintro _ ⟨v,rfl⟩
  let D := diffModel (p:ℤ) t
  let w := reciprocal D *ᵥ v
  have d0 : det D≠0 := by rw [diffDet]; exact nonzero
  have eq : w-rational (companion p t) *ᵥ w=v := by
    calc
      _ = rational D *ᵥ w := by
        rw [diffModel_exact,Matrix.sub_mulVec,Matrix.one_mulVec]
      _ = _ := by rw [show w=reciprocal D *ᵥ v from rfl,Matrix.mulVec_mulVec,
          reciprocalRight d0,Matrix.one_mulVec]
  refine ⟨L w,?_⟩
  change L w-EllipticFrobeniusGroup.frob K a b (L w)=L v
  rw [←frobenius,←map_sub,eq]

/-- The target at this stage is any physical nonsingular short model.
Its order is derived rather than required by the quotient constructor. -/
theorem physical {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    {a b a' b' : ZMod p}
    (smooth : (model a b).Δ≠0) (smooth' : (model a' b').Δ≠0) (t : ℤ)
    (nonzero : (p:ℤ)+1-t≠0)
    (f : (EllipticFrobeniusGroup.baseChanged K a b).toAffine.Point →+
      (EllipticFrobeniusGroup.baseChanged K a' b').toAffine.Point)
    (onto : Function.Surjective f) [Finite f.ker]
    (frob : ∀ P,f (EllipticFrobeniusGroup.frob K a b P)=EllipticFrobeniusGroup.frob K a' b' (f P))
    {ι : Type*} (lifts : ι → (Coords →+ (EllipticFrobeniusGroup.baseChanged K a b).toAffine.Point))
    (action : ∀ ℓ v,lifts ℓ (rational (companion p t) *ᵥ v)=
      EllipticFrobeniusGroup.frob K a b (lifts ℓ v))
    (kernel : f.ker≤⨆ℓ,(lifts ℓ).range) :
    Nat.card (model a b).toAffine.Point=Nat.card (model a' b').toAffine.Point := by
  rw [←EllipticFrobeniusGroup.kernelCard K a b smooth,←EllipticFrobeniusGroup.kernelCard K a' b' smooth']
  exact fixedCard f (EllipticFrobeniusGroup.difference K a b)
    (EllipticFrobeniusGroup.difference K a' b') onto
    (fun P => by
      change f (P-EllipticFrobeniusGroup.frob K a b P)=
        f P-EllipticFrobeniusGroup.frob K a' b' (f P)
      rw [map_sub,frob])
    (kernel.trans (iSup_le (fun ℓ => modelRange t nonzero (lifts ℓ) (action ℓ))))

end EllipticQuotientOrder
set_option linter.hashCommand false in
#print axioms EllipticQuotientOrder.physical
