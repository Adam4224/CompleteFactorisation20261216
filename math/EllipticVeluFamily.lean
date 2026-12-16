module

public import EllipticGeneratedKernel
public import EllipticShortPointScaling

@[expose] public section

/-! Astra 6.2. Construct the actual native quotient family from the
generated stable kernels and the geometric Vélu realizations. The
physical curve labels and their order are fixed by the kernel. -/
noncomputable section
namespace EllipticVeluFamily
open EllipticTraceExceptions EllipticOrdinaryLocalMass EllipticQuotientTorsion
open EllipticGeneratedKernel EllipticPrimeLocalBasis EllipticLocalLatticeGlue
open EllipticUntaggedQuotients EllipticQuotientAutomorphisms
open FastEllipticShortOrbits FastEllipticModelFibres GuardedEllipticArithmetic
open scoped Classical Matrix WeierstrassCurve.Affine FastEllipticShortOrbits
set_option autoImplicit false
set_option maxHeartbeats 9800000
set_option maxRecDepth 15000

abbrev SourceLifts {p m : ℕ} [Fact p.Prime] (c : Curves p m) :=
  BaseLifts (K:=Closure p) (representative c).1.1 (representative c).1.2 (trace p m)

structure Source {p m : ℕ} [Fact p.Prime] (c : Curves p m) where
  lifts : SourceLifts c
  basis : ∀ q : Forms p m, Normalization p (trace p m) (reducedMatrix q).1
  finite : ∀ q,Finite (generated lifts (basis q))
  inclusion : ∀ q (ℓ : AwayPrime p),
    (lifts.lift ℓ).ker≤localLattice (rational (basis q).C) ℓ.1 ℓ.2.1
  decoded : ∀ q,letI : Finite (generated lifts (basis q)) := finite q
    Nonempty (EllipticVeluQuotient.Decoded (generated lifts (basis q)) (stable lifts (basis q)))

local instance finiteKernel {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) :
    Finite (generated S.lifts (S.basis q)) := S.finite q

def decoded {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) :
    EllipticVeluQuotient.Decoded (generated S.lifts (S.basis q)) (stable S.lifts (S.basis q)) :=
  Classical.choice (S.decoded q)

def output {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) : ZMod p×ZMod p :=
  EllipticVeluQuotient.groundValues (generated S.lifts (S.basis q)) (stable S.lifts (S.basis q))

theorem pointCount {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) :
    Nat.card (model (output S q).1 (output S q).2).toAffine.Point=m := by
  have nz : (p:ℤ)+1-trace p m≠0 := by
    have mp : 0<(m:ℤ) := by exact_mod_cast orderPositive c
    unfold trace
    omega
  exact (actualOrder S.lifts (S.basis q) (decoded S q) (representative c).2.1 nz).symm.trans (count c)

def physicalCoefficients {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) :
    Coefficients (ZMod p) (fun k => k∈({m}:Finset ℕ)) :=
  ⟨output S q,(decoded S q).smooth,Finset.mem_singleton.mpr (pointCount S q)⟩

abbrev selected {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) : Curves p m :=
  classOf (physicalCoefficients S q)

def fibre {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) :
    Fibre (selected S q) := ⟨physicalCoefficients S q,rfl⟩

def quotient {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m) :
    Points c →+ Points (selected S q) :=
  (EllipticShortPointScaling.fromRepresentative (selected S q) (fibre S q)).symm.toAddMonoidHom.comp
    (decoded S q).map

def lift {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (ℓ : ℕ) : Coords →+ Points c :=
  if h : ℓ.Prime ∧ ℓ≠p then S.lifts.lift ⟨ℓ,h⟩ else 0

theorem liftAction {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (ℓ : ℕ) (v : Coords) :
    lift S ℓ (rational (companion p (trace p m)) *ᵥ v)=baseFrobenius c (lift S ℓ v) := by
  by_cases h : ℓ.Prime ∧ ℓ≠p
  · simp only [lift,dif_pos h]
    exact S.lifts.action ⟨ℓ,h⟩ v
  · simp only [lift,dif_neg h,AddMonoidHom.zero_apply,map_zero]

theorem kernel {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m)
    (ℓ : ℕ) (prime : ℓ.Prime) (away : ℓ≠p) (v : Coords) :
    quotient S q (lift S ℓ v)=0 ↔ ∀ i,integral ℓ ((rational (S.basis q).C *ᵥ v) i) := by
  let l : AwayPrime p := ⟨ℓ,prime,away⟩
  let e := EllipticShortPointScaling.fromRepresentative (selected S q) (fibre S q)
  have hl : lift S ℓ v=S.lifts.lift l v := by simp only [lift,dif_pos (show ℓ.Prime ∧ ℓ≠p from ⟨prime,away⟩),l]
  rw [hl]
  change e.symm ((decoded S q).map (S.lifts.lift l v))=0 ↔ _
  have hz : e.symm ((decoded S q).map (S.lifts.lift l v)) = 0 ↔
      (decoded S q).map (S.lifts.lift l v) = 0 :=
    ⟨fun h => e.symm.injective (h.trans (map_zero e.symm).symm),
      fun h => (congrArg e.symm h).trans (map_zero e.symm)⟩
  exact hz.trans (actualKernel S.lifts (S.basis q) (decoded S q) (S.inclusion q) l v)

def actual {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) : Quotients p m where
  base := c
  realised := selected S
  basis := S.basis
  lift := lift S
  frobenius := liftAction S
  quotient := quotient S
  kernel ℓ prime away q := kernel S q ℓ prime away

theorem quotientFrobenius {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : Source c) (q : Forms p m)
    (P : Points c) :
    quotient S q (baseFrobenius c P)=baseFrobenius (selected S q) (quotient S q P) := by
  let e := EllipticShortPointScaling.fromRepresentative (selected S q) (fibre S q)
  apply e.injective
  change e (e.symm ((decoded S q).map (baseFrobenius c P)))=
    e (baseFrobenius (selected S q) (e.symm ((decoded S q).map P)))
  let F := EllipticFrobeniusGroup.frob (Closure p) (output S q).1 (output S q).2
  have intertwines : (decoded S q).map (baseFrobenius c P) = F ((decoded S q).map P) :=
    EllipticVeluQuotient.Decoded.commutes _ _ (decoded S q) P
  have scaled :
      e (baseFrobenius (selected S q) (e.symm ((decoded S q).map P))) =
        F (e (e.symm ((decoded S q).map P))) :=
    EllipticShortPointScaling.fromRepresentative_frob (selected S q) (fibre S q) _
  exact (e.apply_symm_apply _).trans
    (intertwines.trans ((congrArg F (e.apply_symm_apply _).symm).trans scaled.symm))


end EllipticVeluFamily
set_option linter.hashCommand false in
#print axioms EllipticVeluFamily.actual
set_option linter.hashCommand false in
#print axioms EllipticVeluFamily.quotientFrobenius
