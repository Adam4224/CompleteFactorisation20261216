module

public import BitOrderedBaseSeed
public import BitAbsoluteSeededSuccess
public import Batteries.Tactic.OpenPrivate
import all BitSeededSuccess

@[expose] public section

/-! The finite-word rough success statement holds for each certified seed
pair separately. The numerical pair needs no first-candidate comparison. -/
namespace BitOrderedSeedSuccess

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open LateOpenedFieldColumns (Seed)
open LateOpenedProbePayoff (Data)
open MainPrivateGenusLimit (Rough squareMapCard)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open NativeMixedLedger (FieldSlot)
open FairStoppedSuffix.Reader (uniform)
open KalaiOuterAcceptance (scale)
open BoundedClassVector (precisionBits)
open private enoughScale from BitSeededSuccess
open scoped Classical Topology

set_option maxHeartbeats 5000000
set_option maxRecDepth 23000

theorem seedPair {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : ProbeTowerAbsolutePool.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop, Odd N → Rough N → ∀ u v : ℕ, ∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀ n m : ℕ, n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀ (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃ widths : ∀ i : FieldSlot (u*v).size,
      NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v),
    ∀ C d : ℕ, ∃ B : ℕ, ∀ L : ℕ, B≤L → (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)≤
      uniform L (fun bits=>BitSeededSuccess.scoreRun
        (BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
          S T large jp env pool widths rh grh C d bits)) := by
  have late' : 12≤k := by omega
  filter_upwards [BitAbsoluteSeededSuccess.packet late rh grh lpp cp models probePos source,
    BoundedClassDraw.original rh grh,LiteralAuxiliaryReachGuard.height late',
    LateMainSourceFloorRecursion.sourceFit late,eventually_ge_atTop (7:ℕ)] with N paid draw arg src room
  intro odd rough u v hu hv nz eq
  subst N
  intro cop n m dn dm S T large jp env pool
  obtain ⟨widths,stopped⟩ := paid odd rough u v rfl cop n m dn dm S T large jp env pool
  have testEq : NativeLiteralPrimeTest.test = fun p=>decide p.Prime := by
    funext p
    exact Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh p).trans decide_eq_true_iff.symm)
  rw [←testEq] at stopped
  let K := scale (u*v)
  let R := LatePrivateCutoffs.raw k (u*v)+1
  obtain ⟨q,classFit,atoms⟩ := draw odd (enoughScale room) (precisionBits K R) R
    (BoundedClassVector.precisionBits_ok K R).1 (by dsimp only [R]; omega)
    (BoundedClassVector.precisionBits_ok K R).2
  have fit (D : Data k (u*v) n m) : LateInternalFloorMachine.Fit k (u*v) D.z.val.1.1 D.z.val.1.2 := by
    have mem := Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
    exact (src _ mem.1 _ mem.2).1
  have hasFields : 0<(((fieldPrimes (M (u*v))) ×ˢ (offsets (M (u*v)))).card : ℝ) := by
    simpa only [Finset.card_product,Nat.cast_mul,envSize] using env
  obtain ⟨p,pmem⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hasFields)
  have support := Finset.mem_product.mp pmem
  letI : Nonempty (KalaiClassLaw.Reduced (u*v)) := KalaiClassLaw.nonempty_reduced (by omega)
  refine ⟨widths,fun C d =>?_⟩
  obtain ⟨B,law⟩ := BitSeededSuccess.lower NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
    S T large jp env pool widths rh grh C d q classFit atoms arg odd cop fit (src _ support.1 _ support.2).2
  refine ⟨B,fun L hb =>?_⟩
  have bound := mul_le_mul_of_nonneg_left stopped (by norm_num : (0:ℝ)≤3/8)
  have coeff : (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)=
      (3/8:ℝ)*((13671/65536:ℝ)/(squareMapCard (u*v):ℝ)) := by rw [←mul_div_assoc]; norm_num
  exact coeff.le.trans (bound.trans (law L hb))

theorem numerical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : ProbeTowerAbsolutePool.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop, ∀ odd : Odd N, Rough N → ∀ u v : ℕ, ∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    ∀ eq : u*v=N, u.Coprime (3*v) → ∀ n m : ℕ, n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀ (hmain : 4≤M (u*v)) (haux : 4≤fieldHeight k (u*v))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    let S := BitOrderedBaseSeed.seed (u*v) n (M (u*v)) (eq.symm ▸ odd) hmain
    let T := BitOrderedBaseSeed.seed (u*v) m (fieldHeight k (u*v)) (eq.symm ▸ odd) haux
    ∃ widths : ∀ i : FieldSlot (u*v).size,
      NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v),
    ∀ C d : ℕ, ∃ B : ℕ, ∀ L : ℕ, B≤L → (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)≤
      uniform L (fun bits=>BitSeededSuccess.scoreRun
        (BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
          S T large jp env pool widths rh grh C d bits)) := by
  filter_upwards [seedPair late rh grh lpp cp models probePos source] with N paid
  intro odd rough u v hu hv nz eq cop n m dn dm hmain haux large jp env pool
  exact paid odd rough u v eq cop n m dn dm _ _ large jp env pool

end BitOrderedSeedSuccess

set_option linter.hashCommand false in
#print axioms BitOrderedSeedSuccess.numerical
