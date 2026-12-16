module

public import EllipticQuotientOrder

@[expose] public section

/-! Astra 6.2. Construct the typed fixed-trace quotient family from
actual short-model outputs carrying only their own point counts.
The equality with the base count is proved on the retained point maps. -/
noncomputable section
namespace EllipticUntaggedQuotients
open EllipticTraceExceptions EllipticOrdinaryLocalMass EllipticQuotientTorsion
open EllipticLocalLatticeGlue EllipticPrimeLocalBasis
open FastEllipticShortOrbits GuardedEllipticArithmetic
open scoped Classical WeierstrassCurve.Affine Matrix
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 16000

theorem count {p m : ℕ} [Fact p.Prime] (c : Curves p m) :
    Nat.card (model (representative c).1.1 (representative c).1.2).toAffine.Point=m :=
  Finset.mem_singleton.mp (representative c).2.2

theorem orderPositive {p m : ℕ} [Fact p.Prime] (c : Curves p m) : 0<m := by
  rw [←count c]
  letI : Nonempty ((model (representative c).1.1 (representative c).1.2).toAffine.Point) := ⟨0⟩
  exact Nat.card_pos

variable {p m : ℕ} [Fact p.Prime] (base : Curves p m)

abbrev Lift := Coords →+ Points base

structure RawTarget (q : Forms p m) (C : Normalization p (trace p m) (reducedMatrix q).1)
    (lifts : ℕ → Lift base) where
  targetOrder : ℕ
  target : Curves p targetOrder
  map : Points base →+ Points target
  onto : Function.Surjective map
  finiteKernel : Finite map.ker
  commutes : ∀ P,map (baseFrobenius base P)=baseFrobenius target (map P)
  supportedKernel : map.ker≤⨆ℓ,(lifts ℓ).range
  localKernel : ∀ (ℓ : ℕ),ℓ.Prime → ℓ≠p → ∀ (v : Coords),
    map (lifts ℓ v)=0 ↔ ∀ i,integral ℓ ((rational C.C *ᵥ v) i)

abbrev Action (lifts : ℕ → Lift base) :=
  ∀ (ℓ : ℕ) (v : Coords),lifts ℓ (rational (companion p (trace p m)) *ᵥ v)=
    baseFrobenius base (lifts ℓ v)

theorem RawTarget.sameOrder {q : Forms p m} {C : Normalization p (trace p m) (reducedMatrix q).1}
    {lifts : ℕ → Lift base} (D : RawTarget base q C lifts) (action : Action base lifts) :
    D.targetOrder=m := by
  have nz : (p:ℤ)+1-trace p m≠0 := by
    have m0 : 0<(m:ℤ) := by exact_mod_cast orderPositive base
    unfold trace
    omega
  letI : Finite D.map.ker := D.finiteKernel
  have eq := EllipticQuotientOrder.physical (K:=AlgebraicClosure (ZMod p))
    (representative base).2.1 (representative D.target).2.1 (trace p m) nz
    D.map D.onto D.commutes lifts action D.supportedKernel
  exact (count D.target).symm.trans (eq.symm.trans (count base))

structure AtOrder (q : Forms p m) (C : Normalization p (trace p m) (reducedMatrix q).1)
    (lifts : ℕ → Lift base) where
  target : Curves p m
  map : Points base →+ Points target
  localKernel : ∀ (ℓ : ℕ),ℓ.Prime → ℓ≠p → ∀ (v : Coords),
    map (lifts ℓ v)=0 ↔ ∀ i,integral ℓ ((rational C.C *ᵥ v) i)

def RawTarget.tag {q : Forms p m} {C : Normalization p (trace p m) (reducedMatrix q).1}
    {lifts : ℕ → Lift base} (D : RawTarget base q C lifts) (action : Action base lifts) :
    AtOrder base q C lifts := by
  have h := D.sameOrder base action
  rcases D with ⟨k,c,f,_onto,_finite,_commutes,_support,kernel⟩
  change k=m at h
  subst k
  exact ⟨c,f,kernel⟩

structure RawFamily where
  basis : ∀ q : Forms p m, Normalization p (trace p m) (reducedMatrix q).1
  lift : ℕ → Lift base
  action : Action base lift
  model : ∀ q, RawTarget base q (basis q) lift

def RawFamily.tag (D : RawFamily base) : Quotients p m where
  base := base
  realised q := ((D.model q).tag base D.action).target
  basis := D.basis
  lift := D.lift
  frobenius := D.action
  quotient q := ((D.model q).tag base D.action).map
  kernel ℓ prime away q := ((D.model q).tag base D.action).localKernel ℓ prime away

theorem RawFamily.originalCount (D : RawFamily base) (q : Forms p m) :
    Nat.card (GuardedEllipticArithmetic.model (representative (D.model q).target).1.1
      (representative (D.model q).target).1.2).toAffine.Point=m :=
  (count (D.model q).target).trans ((D.model q).sameOrder base D.action)

end EllipticUntaggedQuotients
set_option linter.hashCommand false in
#print axioms EllipticUntaggedQuotients.RawFamily.originalCount
