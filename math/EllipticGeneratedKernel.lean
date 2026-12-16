module

public import EllipticVeluQuotient
public import EllipticUntaggedOrdinaryGeometry
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-! Astra 6.2. The subgroup used by the ordinary quotient is the sum of
the prescribed local lattice images. Prime-primary separation gives the
exact local kernel test on each rational lift. -/
noncomputable section
namespace EllipticGeneratedKernel
open EllipticQuotientTorsion (Coords)
open EllipticLocalLatticeGlue EllipticPrimeLocalBasis EllipticVeluDescent
open EllipticFrobeniusGroup EllipticFrobeniusForms
open scoped Classical Matrix WeierstrassCurve.Affine
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

private def primeFree (A : Type*) [AddCommGroup A] (q : ℕ) : AddSubgroup A where
  carrier := {x | ∃ n : ℕ,q.Coprime n ∧ n • x=0}
  zero_mem' := ⟨1,Nat.coprime_one_right _,by simp⟩
  add_mem' := by
    rintro x y ⟨n,nc,nx⟩ ⟨m,mc,my⟩
    refine ⟨n*m,nc.mul_right mc,?_⟩
    change (n*m) • (x+y)=0
    have xz : (n*m) • x=0 := by rw [mul_nsmul,nx,nsmul_zero]
    have yz : (n*m) • y=0 := by rw [mul_nsmul',my,nsmul_zero]
    rw [nsmul_add,xz,yz,add_zero]
  neg_mem' := by
    rintro x ⟨n,nc,h⟩
    exact ⟨n,nc,by rw [neg_nsmul,h,neg_zero]⟩

private theorem killedByCoprime {A : Type*} [AddCommGroup A] {x : A} {m n : ℕ}
    (cop : m.Coprime n) (hm : m • x=0) (hn : n • x=0) : x=0 := by
  have h := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
  rw [cop.gcd_eq_one] at h
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp h)

abbrev AwayPrime (p : ℕ) := {q : ℕ // q.Prime ∧ q≠p}

def localLattice (C : RMatrix) (ℓ : ℕ) (lp : ℓ.Prime) : AddSubgroup Coords where
  carrier := {v | ∀ i,integral ℓ ((C *ᵥ v) i)}
  zero_mem' := by
    intro i
    rw [Matrix.mulVec_zero]
    exact int ℓ lp 0
  add_mem' := by
    intro x y hx hy i
    change integral ℓ ((C *ᵥ (x+y)) i)
    rw [Matrix.mulVec_add]
    exact EllipticPrimeLocalBasis.add lp (hx i) (hy i)
  neg_mem' := by
    intro x hx i
    change integral ℓ ((C *ᵥ (-x)) i)
    rw [Matrix.mulVec_neg]
    exact EllipticPrimeLocalBasis.neg (hx i)

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p} {t : ℤ} {M : MatrixTwo}

structure BaseLifts (a b : ZMod p) (t : ℤ) where
  lift : AwayPrime p → (Coords →+ Points K a b)
  action : ∀ ℓ v,lift ℓ (rational (companion p t) *ᵥ v)=frob K a b (lift ℓ v)
  primary : ∀ ℓ v,∃ n : ℕ,(ℓ.1^n) • lift ℓ v=0

def component (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) (ℓ : AwayPrime p) :
    AddSubgroup (Points K a b) :=
  (localLattice (rational N.C) ℓ.1 ℓ.2.1).map (L.lift ℓ)

def generated (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) :
    AddSubgroup (Points K a b) := ⨆ ℓ,component L N ℓ

theorem liftSupport (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) :
    generated L N≤⨆ ℓ,(L.lift ℓ).range := by
  apply iSup_le
  intro ℓ
  apply le_trans _ (le_iSup (fun q => (L.lift q).range) ℓ)
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

theorem singleComponent (L : BaseLifts (K:=K) a b t) (N : Normalization p t M)
    (q : AwayPrime p) (v : Coords) :
    L.lift q v∈generated L N ↔ L.lift q v∈component L N q := by
  refine ⟨?_,fun h => (le_iSup (component L N) q) h⟩
  have sep : generated L N≤component L N q ⊔ primeFree (Points K a b) q.1 := by
    apply iSup_le
    intro ℓ
    by_cases e : ℓ=q
    · subst ℓ
      exact le_sup_left
    · apply le_trans _ le_sup_right
      rintro _ ⟨w,_,rfl⟩
      obtain ⟨k,kill⟩ := L.primary ℓ w
      have cop := (Nat.coprime_primes q.2.1 ℓ.2.1).mpr (fun he=>e (Subtype.ext he.symm))
      exact ⟨ℓ.1^k,cop.pow_right k,kill⟩
  intro hv
  obtain ⟨x,hx,y,⟨n,nc,ny⟩,eq⟩ := AddSubgroup.mem_sup.mp (sep hv)
  obtain ⟨w,wLat,xEq⟩ := hx
  obtain ⟨i,hi⟩ := L.primary q v
  obtain ⟨j,hj⟩ := L.primary q w
  rw [xEq] at hj
  have xkill : (q.1^(i+j)) • x=0 := by
    rw [pow_add,mul_nsmul',hj,nsmul_zero]
  have vkill : (q.1^(i+j)) • L.lift q v=0 := by
    rw [pow_add,mul_nsmul,hi,nsmul_zero]
  have ykill : (q.1^(i+j)) • y=0 := by
    have yEq : y=L.lift q v-x := (eq_sub_iff_add_eq).mpr (by rw [add_comm]; exact eq)
    rw [yEq,nsmul_sub,vkill,xkill,sub_zero]
  have yz := killedByCoprime (nc.pow_left (i+j)) ykill ny
  rw [yz,add_zero] at eq
  exact ⟨w,wLat,xEq.trans eq⟩

theorem localTest (L : BaseLifts (K:=K) a b t) (N : Normalization p t M)
    (included : ∀ q : AwayPrime p,(L.lift q).ker≤localLattice (rational N.C) q.1 q.2.1)
    (q : AwayPrime p) (v : Coords) :
    L.lift q v∈generated L N ↔ ∀ i,integral q.1 ((rational N.C *ᵥ v) i) := by
  rw [singleComponent L N q]
  constructor
  · rintro ⟨w,wLat,eq⟩
    have k : v-w∈(L.lift q).ker := by
      change L.lift q (v-w)=0
      rw [map_sub,eq,sub_self]
    have h := (localLattice (rational N.C) q.1 q.2.1).add_mem (included q k) wLat
    change v ∈ localLattice (rational N.C) q.1 q.2.1
    simpa only [sub_add_cancel] using h
  · intro hv
    exact ⟨v,hv,rfl⟩

private lemma latticeAction (N : Normalization p t M) (ℓ : AwayPrime p) (v : Coords)
    (hv : v∈localLattice (rational N.C) ℓ.1 ℓ.2.1) :
    rational (companion p t) *ᵥ v∈localLattice (rational N.C) ℓ.1 ℓ.2.1 := by
  intro i
  rw [Matrix.mulVec_mulVec,←N.commutes,←Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact EllipticPrimeLocalBasis.add ℓ.2.1
    (EllipticPrimeLocalBasis.mul ℓ.2.1 (rational_entries ℓ.1 ℓ.2.1 M i 0) (hv 0))
    (EllipticPrimeLocalBasis.mul ℓ.2.1 (rational_entries ℓ.1 ℓ.2.1 M i 1) (hv 1))

theorem stable (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) :
    EllipticVeluDescent.Stable (generated L N) := by
  suffices h : (generated L N).map (frob K a b)≤generated L N from
    fun _ hp => (AddSubgroup.map_le_iff_le_comap.mp h) hp
  rw [generated,AddSubgroup.map_iSup]
  apply iSup_le
  intro ℓ
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  rw [←L.action]
  exact le_iSup (component L N) ℓ ⟨_,latticeAction N ℓ v hv,rfl⟩

theorem unitCard (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) [Finite (generated L N)] :
    ¬p∣Nat.card (generated L N) := by
  intro div
  let G := generated L N
  letI : Fintype G := Fintype.ofFinite G
  have pp : p.Prime := Fact.out
  have div' : p∣Fintype.card G := by rwa [←Nat.card_eq_fintype_card]
  obtain ⟨x,order⟩ := exists_prime_addOrderOf_dvd_card (G:=G) p div'
  have away : G≤primeFree (Points K a b) p := by
    apply iSup_le
    intro ℓ
    rintro _ ⟨w,_,rfl⟩
    obtain ⟨k,h⟩ := L.primary ℓ w
    have cop := (Nat.coprime_primes pp ℓ.2.1).mpr ℓ.2.2.symm
    exact ⟨ℓ.1^k,cop.pow_right k,h⟩
  obtain ⟨n,nc,h⟩ := away x.2
  have eq : n • x=0 := Subtype.ext h
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr eq
  rw [order] at hd
  exact (pp.coprime_iff_not_dvd.mp nc) hd

private theorem finiteSup {A : Type*} [AddCommGroup A] (H J : AddSubgroup A)
    [Finite H] [Finite J] : Finite ↥(H ⊔ J) := by
  let f : H×J → ↥(H ⊔ J) :=
    fun z=>⟨z.1.1+z.2.1,(H ⊔ J).add_mem (AddSubgroup.mem_sup_left z.1.2)
      (AddSubgroup.mem_sup_right z.2.2)⟩
  apply Finite.of_surjective f
  intro z
  obtain ⟨x,hx,y,hy,eq⟩ := AddSubgroup.mem_sup.mp z.2
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext eq⟩

theorem finiteFromSupport (L : BaseLifts (K:=K) a b t) (N : Normalization p t M)
    (S : Finset (AwayPrime p)) (localFinite : ∀ ℓ ∈ S,Finite (component L N ℓ))
    (away : ∀ ℓ ∉ S,component L N ℓ=⊥) : Finite (generated L N) := by
  classical
  have exactSup : generated L N=S.sup (component L N) := by
    apply le_antisymm
    · apply iSup_le
      intro ℓ
      by_cases h : ℓ∈S
      · exact Finset.le_sup h
      · rw [away ℓ h]; exact bot_le
    · apply Finset.sup_le
      intro ℓ _
      exact le_iSup (component L N) ℓ
  rw [exactSup]
  clear away exactSup
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    apply Finite.of_injective (fun _ : ↥(⊥ : AddSubgroup (Points K a b)) => ())
    intro x y _
    exact Subtype.ext (x.2.trans y.2.symm)
  | @insert q S _absent ih =>
    rw [Finset.sup_insert]
    letI : Finite (component L N q) := localFinite q (Finset.mem_insert_self _ _)
    letI : Finite ↥(S.sup (component L N)) :=
      ih (fun ℓ h => localFinite ℓ (Finset.mem_insert_of_mem h))
    exact finiteSup _ _

theorem actualKernel (L : BaseLifts (K:=K) a b t) (N : Normalization p t M)
    [Finite (generated L N)]
    (D : EllipticVeluQuotient.Decoded (generated L N) (stable L N))
    (included : ∀ q : AwayPrime p,(L.lift q).ker≤localLattice (rational N.C) q.1 q.2.1)
    (q : AwayPrime p) (v : Coords) :
    D.map (L.lift q v)=0 ↔ ∀ i,integral q.1 ((rational N.C *ᵥ v) i) := by
  change L.lift q v∈D.map.ker ↔ _
  rw [D.kernel]
  exact localTest L N included q v

theorem actualOrder (L : BaseLifts (K:=K) a b t) (N : Normalization p t M)
    [Finite (generated L N)]
    (D : EllipticVeluQuotient.Decoded (generated L N) (stable L N))
    (smooth : (GuardedEllipticArithmetic.model a b).Δ≠0) (nonzero : (p:ℤ)+1-t≠0) :
    Nat.card (GuardedEllipticArithmetic.model a b).toAffine.Point=
      Nat.card (GuardedEllipticArithmetic.model
        (EllipticVeluQuotient.groundValues (generated L N) (stable L N)).1
        (EllipticVeluQuotient.groundValues (generated L N) (stable L N)).2).toAffine.Point :=
  EllipticVeluQuotient.Decoded.physicalOrder (generated L N) (stable L N) D
    smooth t nonzero L.lift L.action (liftSupport L N)

end EllipticGeneratedKernel
set_option linter.hashCommand false in
#print axioms EllipticGeneratedKernel.localTest
set_option linter.hashCommand false in
#print axioms EllipticGeneratedKernel.stable
set_option linter.hashCommand false in
#print axioms EllipticGeneratedKernel.unitCard
set_option linter.hashCommand false in
#print axioms EllipticGeneratedKernel.actualKernel
set_option linter.hashCommand false in
#print axioms EllipticGeneratedKernel.actualOrder
