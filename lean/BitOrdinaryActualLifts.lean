module

public import BitEllipticMultiplicationFibre
public import BitEllipticFrobeniusMinusKernel
public import BitPrimaryCyclicAnchor
public import BitPrimaryCompanionLift
public import BitVeluOrdinaryCharacteristicSource
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-! Astra 6.2. An actual curve in the prescribed ordinary trace class
has the companion-coordinate lifts used by the exact ordinary target
caller. A finite anchor at each prime away from p is sufficient. -/
noncomputable section
namespace BitOrdinaryActualLifts
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticTraceExceptions EllipticOrdinaryLocalMass EllipticOrdinaryVeluSource
open EllipticGeneratedKernel EllipticFiniteGeneratedKernel
open EllipticPrimeLocalBasis EllipticLocalLatticeGlue
open BitPrimaryTorsionTower
open FastEllipticPublished (centred)
open FastEllipticShortOrbits (representative)
open EllipticOrdinaryVeluAdditiveSource (two_ne_zero)
open scoped Classical Matrix WeierstrassCurve.Affine
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4400

variable {p m : ℕ} [Fact p.Prime] (c : Curves p m) (p3 : 3<p) (middle : centred p m)
local notation "a₀" => Prod.fst (Subtype.val (representative c))
local notation "b₀" => Prod.snd (Subtype.val (representative c))
local notation "Clo" => AlgebraicClosure (ZMod p)
local notation "G" => Points Clo a₀ b₀
local notation "F" => frob Clo a₀ b₀
local notation "t" => trace p m
local notation "smooth" => And.left (Subtype.property (representative c))

private theorem card_curve : Nat.card (model a₀ b₀).toAffine.Point=m := Finset.mem_singleton.mp (representative c).2.2

include p3 in
private theorem char : ∀ P : G,F (F P)=t • F P-(p:ℤ) • P := by
  intro P
  have e := BitEllipticFrobeniusCharacteristic.pointwise (K:=Clo) smooth p3 P
  rw [card_curve c] at e
  change F (F P)-t • F P+(p:ℤ) • P=0 at e
  apply sub_eq_zero.mp
  calc
    _ = F (F P)-t • F P+(p:ℤ) • P := by abel
    _ = 0 := e

variable (ℓ : AwayPrime p)
local instance ellPrime : Fact ℓ.val.Prime := ⟨ℓ.property.1⟩

include p3 in
private theorem count (k : ℕ) : Nat.card (torsion G (ℓ.val^k))=ℓ.val^(2*k) := by
  have pos : 0<ℓ.val^k := pow_pos ℓ.property.1.pos _
  have unit : ¬p∣ℓ.val^k := by
    intro e
    have h := (Fact.out : p.Prime).dvd_of_dvd_pow e
    exact ℓ.property.2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) ℓ.property.1).mp h).symm
  change Nat.card (BitEllipticMultiplicationFibre.Torsion (K:=Clo) (a:=a₀) (b:=b₀) (ℓ.val^k))=_
  rw [BitEllipticMultiplicationFibre.card_torsion smooth (two_ne_zero p3) pos unit,←pow_mul,Nat.mul_comm k 2]

private theorem signedRep {N : ℕ} (big : p<N) (z : ZMod N) :
    ∃ r : ℤ,(r:ZMod N)=z ∧ -(N:ℤ)<r ∧ r<N ∧ 0≤t*r := by
  letI : NeZero N := ⟨((Nat.zero_le p).trans_lt big).ne'⟩
  have modEq : ((z.val:ℕ):ZMod N)=z := ZMod.natCast_zmod_val z
  have small : (z.val:ℤ)<(N:ℤ) := by exact_mod_cast z.val_lt
  have Npos : (0:ℤ)<N := by exact_mod_cast (Nat.zero_le p).trans_lt big
  by_cases h : 0≤t
  · exact ⟨z.val,by rwa [Int.cast_natCast],by omega,small,mul_nonneg h (by positivity)⟩
  by_cases zd : z.val=0
  · have h' := modEq
    rw [zd,Nat.cast_zero] at h'
    exact ⟨0,by simpa only [Int.cast_zero] using h',by omega,Npos,by simp⟩
  refine ⟨(z.val:ℤ)-N,?_,by omega,by omega,mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,sub_zero,modEq]

include middle in
private theorem norm_pos (r : ℤ) : 0<r^2-t*r+(p:ℤ) := by
  have e := (discrRange (Fact.out : p.Prime).pos middle).2.1
  change t^2-4*(p:ℤ)<0 at e
  nlinarith only [e,sq_nonneg (2*r-t)]

private theorem norm_lt {N : ℕ} (big : p<N) {r : ℤ} (lo : -(N:ℤ)<r) (hi : r<N) (same : 0≤t*r) :
    r^2-t*r+(p:ℤ)<(N:ℤ)^2 := by
  have castBig : (p:ℤ)<N := by exact_mod_cast big
  have before : 1≤(N:ℤ)-r := by omega
  have after : 1≤(N:ℤ)+r := by omega
  by_cases sign : 0≤r
  · have e : (N:ℤ)+r≤((N:ℤ)-r)*((N:ℤ)+r) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right before (by omega : 0≤(N:ℤ)+r)
    nlinarith only [e,sign,castBig,same]
  · have e : (N:ℤ)-r≤((N:ℤ)-r)*((N:ℤ)+r) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left after (by omega : 0≤(N:ℤ)-r)
    nlinarith only [e,sign,castBig,same]

include p3 middle in
private theorem primitive_anchor (k : ℕ) (big : p<ℓ.val^(k+1)) :
    ∃ P : G,ℓ.val^(k+1) • P=0 ∧
      ∀ r s : ℤ,r • P+s • F P=0→(ℓ.val:ℤ)∣r ∧ (ℓ.val:ℤ)∣s := by
  let n := ℓ.val^(k+1)
  let E := BitPrimaryBasisLevels.equivalent (count c p3 ℓ) k
  apply BitPrimaryCyclicAnchor.anchor (count c p3 ℓ) F k
  intro z
  by_contra! all
  obtain ⟨r,rmod,lo,hi,same⟩ := signedRep (m:=m) big z
  let H := torsion G n
  letI : Finite H := Nat.finite_of_card_ne_zero (by
    change Nat.card (torsion G (ℓ.val^(k+1)))≠0
    rw [count c p3 ℓ]
    exact pow_ne_zero _ ℓ.property.1.ne_zero)
  have kills : ∀ q : H,F q.val=r • q.val := by
    intro q
    have e := all q
    change BitPrimaryCyclicAnchor.torsionEnd F n q=E (z • E.symm q) at e
    rw [←rmod,Int.cast_smul_eq_zsmul,map_zsmul,E.apply_symm_apply] at e
    exact congrArg Subtype.val e
  have traceCount : BitEllipticFrobeniusMinusDegree.traceAt a₀ b₀=t := by
    unfold BitEllipticFrobeniusMinusDegree.traceAt
    rw [card_curve c]
  have pos : 0<r^2-BitEllipticFrobeniusMinusDegree.traceAt a₀ b₀*r+(p:ℤ) := by
    rw [traceCount]
    exact norm_pos (p:=p) (m:=m) middle r
  have B := BitEllipticFrobeniusMinusKernel.bound smooth (two_ne_zero p3) p3 r pos H kills
  rw [traceCount] at B
  have Ch : Nat.card H=n^2 := by
    change Nat.card (torsion G (ℓ.val^(k+1)))=(ℓ.val^(k+1))^2
    rw [count c p3 ℓ,←pow_mul,Nat.mul_comm 2 (k+1)]
  rw [Ch,Nat.cast_pow] at B
  exact (not_le_of_gt (norm_lt (m:=m) big lo hi same)) B

private def level : ℕ := if p<ℓ.val then 0 else p

private theorem size_level : p<ℓ.val^(level ℓ+1) := by
  unfold level
  split
  · next e => simpa only [show 0+1=1 from rfl,pow_one] using e
  · exact (Nat.lt_succ_self p).trans (Nat.lt_pow_self ℓ.property.1.one_lt)

def common : ℤ := ((p-1).factorial^p:ℕ)

theorem common_unit : ¬(p:ℤ)∣common (p:=p) := by
  intro e
  change (p:ℤ)∣(((p-1).factorial^p:ℕ):ℤ) at e
  have d := (Fact.out : p.Prime).dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp e)
  have bad := (Fact.out : p.Prime).dvd_factorial.mp d
  exact (not_le_of_gt (Nat.sub_lt (Fact.out : p.Prime).pos (by decide : 0<1))) bad

private theorem common_clears : ((ℓ.val^(level ℓ):ℕ):ℤ)∣common (p:=p) := by
  apply Int.natCast_dvd_natCast.mpr
  unfold level
  split
  · rw [pow_zero]; exact one_dvd _
  · next e =>
    have bound : ℓ.val≤p-1 := by have h := ℓ.property.2; omega
    exact pow_dvd_pow_of_dvd (Nat.dvd_factorial ℓ.property.1.pos bound) p

include p3 middle in
theorem localSource :
    ∃ L : (Fin 2→ℚ)→+G,
      (∀ v,L (rational (companion p t) *ᵥ v)=F (L v)) ∧
      (∀ v,∃ k : ℕ,ℓ.val^k • L v=0) ∧
      (∀ v,(∀ i, integral ℓ.val (v i))→L v=0) ∧
      (∀ v,L v=0→∀ i,integral ℓ.val ((common (p:=p):ℚ)*v i)) := by
  obtain ⟨P,hP,primitive⟩ := primitive_anchor c p3 middle ℓ (level ℓ) (size_level ℓ)
  obtain ⟨L,actions,primary,zeros,bound⟩ := BitPrimaryCompanionLift.local_lift F p t (char c p3)
    (count c p3 ℓ) (Nat.succ_pos (level ℓ)) P hP primitive
  have clear : ((ℓ.val^((level ℓ+1)-1):ℕ):ℤ)∣common (p:=p) := by simpa using common_clears ℓ
  exact ⟨L,actions,primary,zeros,fun v e=>bound v _ e clear⟩

/-- The caller's full LiftSource is constructed from an actual curve of
the indicated cardinality. No primary coordinate system is assumed. -/
def fromCurve : LiftSource p m := by
  let L (ℓ : AwayPrime p) := (localSource c p3 middle ℓ).choose
  have hx (ℓ : AwayPrime p) := (localSource c p3 middle ℓ).choose_spec
  let S : EllipticVeluFamily.SourceLifts c :=
    { lift := L
      action := fun ℓ=> (hx ℓ).1
      primary := fun ℓ=> (hx ℓ).2.1 }
  exact
    { base := c
      lifts := S
      integral := fun ℓ=> (hx ℓ).2.2.1
      denominator := common (p:=p)
      bound := fun ℓ=> (hx ℓ).2.2.2
      unit := common_unit }

/-- The remaining ordinary input is one actual curve in each class,
together with the matching and scalar composite traces for its
constructed quotients. -/
def BaseAndCompositeTrace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],∀ p3 : 3<p,∀ m,∀ middle : centred p m,
    ∀ ordinary : EllipticOrdinaryTarget.ordinaryTrace p m,
      ∃ c : Curves p m,
        BitVeluOrdinaryCharacteristicSource.CompositeSource
          (BitVeluOrdinaryCharacteristicSource.actualSource (fromCurve c p3 middle) ordinary p3) p3

theorem target (grh : CharacterAbel.GRH) (arithmetic : BaseAndCompositeTrace) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice := by
  apply BitVeluOrdinaryCharacteristicSource.target grh
  intro p hp p3 m middle ordinary
  obtain ⟨c,comp⟩ := arithmetic p p3 m middle ordinary
  exact ⟨fromCurve c p3 middle,comp⟩

end BitOrdinaryActualLifts

set_option linter.hashCommand false in
#print axioms BitOrdinaryActualLifts.fromCurve
set_option linter.hashCommand false in
#print axioms BitOrdinaryActualLifts.target
