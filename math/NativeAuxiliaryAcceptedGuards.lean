module

public import NativeEmptyCrtGuard
public import PhysicalAuxiliaryCountLaw
public import PhysicalRationalNonunit
public import AuxiliaryCompletedLaw
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. The actual auxiliary setup preserves each rational unit
fibre. The unmarked law also charges incomplete coefficient words. -/
noncomputable section
namespace NativeAuxiliaryAcceptedGuards
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation AuxiliaryPrintedScales AuxiliaryPrintedProfile
open AuxiliaryTwentyReferences OriginalFieldLaw OriginalFiniteCoefficientLaw
open PhysicalFiniteSampler PhysicalAcceptedMoments PhysicalAuxiliaryCountLaw
open FiniteExpectation
open scoped Classical Topology BigOperators
open private slotOverhead from OriginalPhysicalSetupPool
set_option maxHeartbeats 2600000
set_option maxRecDepth 14500

theorem nonunits (rh : RiemannHypothesis) (K : ℝ) (_kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,
    originalMean (height d N) (fun Q _=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1)≤exp (-(K*H N)) := by
  let a : ℝ := 1/(2*d)
  have ap : 0<a := by dsimp [a]; have := constants.1; positivity
  filter_upwards [AuxiliaryFieldGeometry.logHeightBound d constants.1,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually AuxiliaryFieldGeometry.priceSmall,
    slotOverhead,scaleTop.eventually_ge_atTop (2*(K+1)/a),timeTop.eventually_gt_atTop 0,
    workTop.eventually_ge_atTop ((4*log 32)/a),eventually_gt_atTop (0:ℕ)]
    with N ht m32 mprice bits scale hp wide Np
  let M:=height d N
  let X:ℝ:=M
  have xp : 0<X := ht.1
  have lx : 0<log X := log_pos (by dsimp only [X,M];exact_mod_cast (show 1<height d N by omega))
  have half : 32≤X^(1/4:ℝ) := by
    rw [rpow_def_of_pos xp]
    apply (exp_log (by norm_num : (0:ℝ)<32)).symm.le.trans (exp_le_exp.mpr _)
    have z := (div_le_iff₀ ap).mp wide
    linarith only [z,ht.2.1,show log X=log (height d N:ℝ) from rfl]
  have hlog:=log_le_rpow_div xp.le (show (0:ℝ)<1/4 by norm_num)
  have line : 8*log X≤X^(1/2:ℝ) := by
    rw [show (1/2:ℝ)=1/4+1/4 by norm_num,rpow_add xp]
    nlinarith only [hlog,mul_le_mul_of_nonneg_right half (rpow_nonneg xp.le (1/4:ℝ))]
  have big : exp ((K+1)*H N)≤((fieldPrimes M).card:ℝ) := calc
    _ ≤ X^(1/2:ℝ) := by
      rw [rpow_def_of_pos xp]
      apply exp_le_exp.mpr
      have sc := mul_le_mul_of_nonneg_right ((div_le_iff₀ ap).mp scale) hp.le
      have hh : a*workScale N≤log X := ht.2.1
      have ge : (rootScale N*a)*H N≤log X := by
        change a*(rootScale N*H N)≤log X at hh
        convert hh using 1; ring
      nlinarith only [sc,ge]
    _ ≤ X/(8*log X) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) lx)).mpr
      have a0:=mul_le_mul_of_nonneg_left line (rpow_nonneg xp.le (1/2:ℝ))
      rw [←rpow_add xp,show (1/2:ℝ)+1/2=1 by norm_num,rpow_one] at a0
      exact a0
    _ ≤ _ := fieldCount rh m32 mprice
  have fp := (exp_pos _).trans_le big
  have off : 0<(offsets M).card := by
    dsimp only [offsets,M]
    rw [Nat.card_Ioc]
    omega
  have bd := PhysicalRationalNonunit.finite Np (Nat.cast_pos.mp fp) off
  have num : (N.size:ℝ)≤exp (H N) := by linarith only [bits]
  exact bd.trans (calc
    _ ≤ exp (H N)/exp ((K+1)*H N) :=
      (div_le_div_of_nonneg_right num fp.le).trans (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) big)
    _ = _ := by rw [←exp_sub];congr 1;ring)

theorem emptyMass {n Q r N : ℕ} (jp : 0<N.size)
    (f : FieldIncidences.Form (n+2)) (s : ZMod 1) :
    let P := vectors (noise N) N.size (Nat.pow_pos (by decide)) jp (n+2)
    let S := accepts id (emptySystem (n+2)).event
    1-P.prob S=AuxiliaryCompletedLaw.missing (Q:=Q) (r:=r) N f s := by
  intro P S
  have eq : P.prob S=OriginalSignedRootTape.finiteMass N.size (noise N) (Set.univ : Set (Fin (n+2)→ℤ)) := by
    dsimp only [P,S]
    rw [emptyEvent]
    exact PhysicalMarkedGuardMeasure.mass _ _ _ _ _
  rw [eq]
  simp only [OriginalSignedRootTape.finiteMass,Set.indicator_univ,AuxiliaryCompletedLaw.missing,
    AuxiliaryFiniteTransfer.finite,if_pos rfl,if_true]

theorem emptyMissing {R : Row} (row : R∈table) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ n Q r : ℕ,n+2=ActualFieldDegree.degree d N →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod 1),
      AuxiliaryCompletedLaw.missing (Q:=Q) (r:=r) N f s≤exp (-(K*H N)) := by
  filter_upwards [AuxiliaryFiniteTransfer.original row,OriginalSignedRootTape.precisionRate K kp.le,
    timeTop.eventually_gt_atTop 0,geometry] with N transfer precision hp geo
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
      FibreWeights.positive (CoefficientLaw.summable sp) (fun c=>(exp_pos _).le)
        (j := fun _=>0) (exp_pos _)
    exact div_self total.ne'
  rw [idealOne] at data
  have v := (abs_le.mp data).1
  have price : AuxiliaryCompletedLaw.missing (Q:=Q) (r:=r) N f s≤16*((1:ℕ):ℝ)*exp (-(N.size:ℝ)^10) := by
    unfold AuxiliaryCompletedLaw.missing
    linarith only [v]
  have x := precision 1 (by decide) (Nat.pow_pos (by decide)) _ le_rfl
  have z : (D N)^(-8*B N)≤1 := rpow_le_one_of_one_le_of_nonpos geo.1
    (by have s : 0≤B N := by unfold B;positivity
        linarith only [s])
  have small : exp (-(K*H N))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kp.le hp.le))
  exact price.trans (x.trans ((mul_le_of_le_one_right (sq_nonneg _) z).trans
    (by rw [neg_mul,pow_two];exact mul_le_of_le_one_right (exp_pos (-(K*H N))).le small)))

theorem fibreLoss {R : Row} (row : R∈table) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀{n M Q r q : ℕ},n+2=ActualFieldDegree.degree d N →
    ∀{b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
    Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) → q≤alphabet mainD 2048 N →
    (s : ZMod q) → (q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q r s) → ∀jp : 0<N.size,
      1-(tape (Q:=Q) (r:=r) N jp (base.form Q r) s).prob
        (accept (N:=N) Q r (base.form Q r))≤2*exp (-(K*H N)) := by
  filter_upwards [PhysicalCrtGuardTransfer.auxiliary (ι:=Fin 0) K 2049 kp (by norm_num),
    PhysicalCrtGuardTransfer.auxiliary (ι:=Unit) K 2049 kp (by norm_num),emptyMissing row K kp,
    (alphabetScale mainD 2048 constants.2.2.1 (by norm_num)).eventually
      (gt_mem_nhds (show (2048:ℝ)<2049 by norm_num)),
    timeTop.eventually_gt_atTop 0]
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

end NativeAuxiliaryAcceptedGuards
