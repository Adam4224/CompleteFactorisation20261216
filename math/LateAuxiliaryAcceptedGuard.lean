module

public import LateAuxiliaryRootLaw
public import NativeAuxiliaryAcceptedGuards
import all OriginalPhysicalSetupPool
import all PhysicalCrtGuardTransfer

@[expose] public section

/-! Astra 6.2. The actual late auxiliary field-setup loss on both
rooted and unmarked tapes. The degree is the generated degree, while
the CRT index and coefficient noise are the original physical ones. -/
noncomputable section
namespace LateAuxiliaryAcceptedGuard
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase FifthOwnRationalPopulation
open AuxiliaryPrintedScales LateAuxiliarySchedule
open OriginalFieldLaw CompatibleFiniteRoots NativeAuxiliaryAcceptedGuards
open PhysicalAuxiliaryCountLaw PhysicalFiniteSampler PhysicalAcceptedMoments PhysicalRootGuardPrice
open OriginalFiniteCoefficientLaw (vectors)
open scoped Classical Topology BigOperators
open private conditions from PhysicalCrtGuardTransfer
open private slotOverhead from OriginalPhysicalSetupPool
set_option maxHeartbeats 7700000
set_option maxRecDepth 18000

theorem joint {idx : ℕ} (late : 12≤ idx) {ι : Type*} [Fintype ι]
    (K C : ℝ) (kp : 0<K) (cp : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],
    Odd N → MainPrivateGenusLimit.Rough N → ∀{n M Q r : ℕ},n+2=fieldDegree idx N →
    ∀{b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),Q∈fieldPrimes M → r∈offsets M →
    IsUnit (Q:ZMod N) → ∀(g : System ι (n+2)),(∀i,0<g.r i) → log (g.index:ℝ)≤C*H N →
    ∀(jp : 0<N.size),1-(rootLaw g (noise N) N.size (Nat.pow_pos (by decide)) jp).prob
      (accept (N:=N) Q r (base.form Q r))≤exp (-(K*H N)) := by
  filter_upwards [PhysicalRootGuardPrice.aux K C kp cp,slotOverhead,scaleTop.eventually_ge_atTop (2*C+1),
    timeTop.eventually_gt_atTop 0,mainRanges,LateAuxiliaryRootLaw.guards late,
    InputDegreeScale.sizeTop.eventually_ge_atTop 4096,
    AuxiliaryPhysicalPair.noiseDominates 1 (C+1) (by norm_num) (by linarith only [cp])]
    with N price bits scale hp ranges degree large noisePrice
  intro ne odd rough n M Q r deg b base hq hr qu g counts cap jp
  have room : (2*C+1)*H N≤workScale N := mul_le_mul_of_nonneg_right scale hp.le
  have small : log (g.index:ℝ)≤log (Y N) := by
    rw [Y,log_pow]
    nlinarith only [ranges.1,room,cap,hp,mul_nonneg cp hp.le]
  have mi := PhysicalCrtGuardTransfer.mod_le_index g counts
  have ml := log_le_log (Nat.cast_pos.mpr g.modPos : (0:ℝ)<g.modulus) (Nat.cast_le.mpr mi)
  have md := ml.trans cap
  have size : n+2≤N.size := deg ▸ (degree 1 (by decide) (Nat.pow_pos (by decide))).2.1
  have sp : 0<noise N := Nat.pow_pos (by decide)
  obtain ⟨cop,flat,width,imax⟩ := conditions g rough large size sp bits small mi
    (by linarith only [md,noisePrice.1])
  exact (rejection base hq hr qu odd g cop N.size _ ((by decide : 64≤4096).trans large) sp size flat width imax
    (Y N) (pow_pos (by norm_num) _) (prime_floor rough)).trans (price _ g.modPos md)

private theorem missing {idx : ℕ} (late : 12≤ idx) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀n Q r : ℕ,n+2=fieldDegree idx N →
      ∀(f : FieldIncidences.Form (n+2)) (s : ZMod 1),
      AuxiliaryCompletedLaw.missing (Q:=Q) (r:=r) N f s≤exp (-(K*H N)) := by
  filter_upwards [LateAuxiliaryRootLaw.finite late,LateAuxiliaryRootLaw.guards late,
    OriginalSignedRootTape.precisionRate K kp.le,timeTop.eventually_gt_atTop 0,geometry]
    with N transfer guards precision hp geo
  intro n Q r deg f s
  have cap : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have data := (transfer n 1 Q r deg cap (Or.inl rfl) f s (Or.inl rfl)
    (fun _=>1) (by simp)).2.2
  have idealOne : AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s (fun _=>1)=1 := by
    change FibreWeights.mean (CoefficientLaw.raw (noise N:ℝ)) (fun _ : Fin (n+2)→ℤ=>1)=1
    unfold FibreWeights.mean
    simp only [mul_one]
    have sp : (1:ℝ)≤noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have total : 0<∑'c : Fin (n+2)→ℤ,CoefficientLaw.raw (noise N:ℝ) c :=
      FibreWeights.positive (CoefficientLaw.summable sp) (fun c=>(exp_pos _).le) (j := fun _=>0) (exp_pos _)
    exact div_self total.ne'
  rw [idealOne] at data
  have v := (abs_le.mp data).1
  have price : AuxiliaryCompletedLaw.missing (Q:=Q) (r:=r) N f s≤16*((1:ℕ):ℝ)*exp (-(N.size:ℝ)^10) := by
    unfold AuxiliaryCompletedLaw.missing
    linarith only [v]
  have x := precision 1 (by decide) (guards 1 (by decide) cap).2.2.1 _ le_rfl
  have B0 : 0≤IntegerInputScales.B N := by unfold IntegerInputScales.B;positivity
  have z := rpow_le_one_of_one_le_of_nonpos geo.1
    (show -8*IntegerInputScales.B N≤0 by linarith only [B0])
  have small : exp (-(K*H N))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kp.le hp.le))
  exact price.trans (x.trans ((mul_le_of_le_one_right (sq_nonneg _) z).trans
    (by rw [neg_mul,pow_two];exact mul_le_of_le_one_right (exp_pos (-(K*H N))).le small)))

theorem original {idx : ℕ} (late : 12≤ idx) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀{n M Q r q : ℕ},n+2=fieldDegree idx N →
    ∀{b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
    Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) → q≤alphabet mainD 2048 N →
    (s : ZMod q) → (q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q r s) → ∀jp : 0<N.size,
      1-(tape (Q:=Q) (r:=r) N jp (base.form Q r) s).prob
        (accept (N:=N) Q r (base.form Q r))≤2*exp (-(K*H N)) := by
  have md : 0<mainD := by norm_num [mainD]
  filter_upwards [joint late (ι:=Fin 0) K 2049 kp (by norm_num),
    joint late (ι:=Unit) K 2049 kp (by norm_num),missing late K kp,
    (alphabetScale mainD 2048 md (by norm_num)).eventually
      (gt_mem_nhds (show (2048:ℝ)<2049 by norm_num)),timeTop.eventually_gt_atTop 0]
    with N unmarked rooted missing alph hp
  intro nz odd rough n M Q r q dn b base hQ hr qu cap s kind jp
  rcases kind with rfl|⟨pr,q2,adm⟩
  · let g := emptySystem (n+2)
    have idx : g.index=1 := by simp [g,CompatibleFiniteRoots.System.index]
    have index : log (g.index:ℝ)≤2049*H N := by rw [idx,Nat.cast_one,log_one];positivity
    have loss := unmarked odd rough dn base hQ hr qu g (fun i=>Fin.elim0 i) index jp
    let P := vectors (noise N) N.size (Nat.pow_pos (by decide)) jp (n+2)
    let A := accept (N:=N) Q r (base.form Q r)
    have out := NativeEmptyCrtGuard.removeCondition P (accepts id g.event) A
    change 1-P.prob A≤(1-P.prob (accepts id g.event))+
      (1-(rootLaw g (noise N) N.size (Nat.pow_pos (by decide)) jp).prob A) at out
    have price := (emptyMass (Q:=Q) (r:=r) jp (base.form Q r) s).trans_le (missing _ _ _ dn _ _)
    exact (out.trans (add_le_add price loss)).trans_eq (by ring)
  · letI : Fact q.Prime := ⟨pr⟩
    let g := FifthChildRootLaw.system (base.form Q r) s q2 adm
    have idx := (FifthChildRootLaw.systemSize (base.form Q r) s q2 adm).2
    have le : log (g.index:ℝ)≤2049*H N := by
      rw [idx]
      exact (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr cap)).trans
        (show log (alphabet mainD 2048 N:ℝ)≤2049*H N from ((div_lt_iff₀ hp).mp alph).le)
    have loss := rooted odd rough dn base hQ hr qu g (fun _=>show 0<1 by decide) le jp
    have ev := FifthChildRootLaw.systemEvent (base.form Q r) s q2 adm
    unfold rootLaw at loss
    change _-(conditioned _ (accepts id g.event)).prob _≤_ at loss
    rw [ev] at loss
    dsimp only [tape]
    rw [if_neg (by omega : q≠1)]
    exact loss.trans (by have := exp_pos (-(K*H N));linarith)

end LateAuxiliaryAcceptedGuard
#print axioms LateAuxiliaryAcceptedGuard.joint
#print axioms LateAuxiliaryAcceptedGuard.original
