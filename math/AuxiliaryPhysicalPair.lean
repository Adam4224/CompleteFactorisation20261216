module

public import AuxiliarySpectralReserve

@[expose] public section

/-! Astra 6.2. Both actual directions of each tagged auxiliary pair and
its own common coefficient tape, including the unconditioned draw. -/
noncomputable section
namespace AuxiliaryPhysicalPair
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryPrintedEndpoint
open FifthChildAlgebra BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open scoped Topology Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

theorem noiseDominates (E S : ℝ) (ep : 0<E) (sp : 0<S) :
    ∀ᶠ N : ℕ in atTop, S*H N≤log (noise N:ℝ) ∧ log (alphabet d E N:ℝ)≤(E+1)*H N := by
  filter_upwards [AuxiliaryActualRootLaw.wide (2*S) (by positivity),
    AuxiliaryPointDensity.cap d E constants.1 ep] with N wide cap
  have ceil := Nat.le_ceil (sqrt (N.size:ℝ))
  have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have z := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg ⌈sqrt (N.size:ℝ)⌉₊ : (0:ℝ)≤_)
  refine ⟨?_,cap _ (Nat.pow_pos (by decide)) le_rfl⟩
  simp only [noise,Nat.cast_pow,log_pow,Nat.cast_ofNat]
  linarith only [wide,ceil,z]

theorem flat (E : ℝ) (ep : 0<E) :
    ∀ᶠ N : ℕ in atTop,1≤(noise N:ℝ) ∧
      GaussianFibres.thetaError ((noise N:ℝ)/(sqrt 6*(alphabet d E N:ℝ)^2))<1 := by
  filter_upwards [noiseDominates E (2*(E+1)+1) ep (by positivity),timeTop.eventually_ge_atTop (log 3)]
    with N h room
  let V := alphabet d E N
  let σ := (noise N:ℝ)
  have vr : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sr : 0<σ := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sp : 1≤σ := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have z6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have scale : 3*(V:ℝ)^2≤σ := by
    apply (log_le_log_iff (mul_pos (by norm_num) (pow_pos vr 2)) sr).mp
    rw [log_mul (by norm_num : (3:ℝ)≠0) (pow_ne_zero _ vr.ne'),log_pow]
    obtain ⟨high,low⟩ := h
    change (2*(E+1)+1)*H N≤log σ at high
    change log (V:ℝ)≤(E+1)*H N at low
    norm_num only [Nat.cast_ofNat]
    linarith only [high,low,room]
  have sqrt3 : sqrt (6:ℝ)≤3 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤6),z6]
  have sc := (mul_le_mul_of_nonneg_right sqrt3 (sq_nonneg (V:ℝ))).trans scale
  have an := GaussianFibres.thetaErrorAntitone zero_lt_one ((one_le_div (mul_pos z6 (pow_pos vr 2))).mpr sc)
  have small : GaussianFibres.thetaError 1≤2/3 := by
    have b : exp (-Real.pi)≤1/4 := by
      rw [exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp Real.pi,Real.pi_gt_three])
    unfold GaussianFibres.thetaError
    simp only [one_pow,mul_one]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [b])).mpr
    linarith only [b]
  exact ⟨sp,(an.trans small).trans_lt (by norm_num)⟩

def axisOK (N q Q r : ℕ) (v : ℕ×ℕ) (K : ℝ) : Prop :=
  ∀P : ℕ,0<P → P≤alphabet mainD 2048 N →
    8*workScale N≤15*log (AuxiliaryPointDensity.radius d N q Q r v)-
      33*log (((FifthSourceUnit.step Q r v).natAbs:ℝ)*K)-15*log (P:ℝ)

theorem actual {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p n Q r : ℕ,0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
    requests R N q p → n+2=degree d N → Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
    ∀(s : ZMod q), (q=1 ∨ admissible q Q r s) → ∀f : FieldIncidences.Form (n+2),
    let P := AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r s
    ∀v∈P,∀w∈P,v≠w → ∃(g : Geometry) (root : Root g n) (input : Input g n root),
      (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
      g.σ=(noise N:ℝ) ∧ g.width=(alphabet d (value R.width) N:ℝ) ∧ root.q=(q:ℤ) ∧
      input.F=FieldIncidences.evaluation f v ∧ input.F'=FieldIncidences.evaluation f w ∧
      input.h=FifthSourceUnit.step Q r v ∧ input.h'=FifthSourceUnit.step Q r w ∧
      ((q=1 ∧ root=FifthSourcePairCase.ownRoot g n) ∨
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val) ∧
      axisOK N q Q r v (MainInternalSpectralPair.price g n root) ∧
      axisOK N q Q r w (MainInternalSpectralPair.price g n root) := by
  filter_upwards [AuxiliarySpectralReserve.axis row,flat _ (realRow row).1,requestCaps row,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2]
    with N cost noiseBound caps yc
  intro q p n Q r pp cond req _ hQ hr s phase f P v hv w hw ne
  let M := height d N
  let V := alphabet d (value R.width) N
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have qhi := (caps q p qp pp req).2.1
  have vv : PointData q (M*V) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physical s pp hQ hr hv)
  have ww : PointData q (M*V) M V Q r s w := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physical s pp hQ hr hw)
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww ne noiseBound.1 noiseBound.2
  have left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  have right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  have anchor : ∃(root : Root g n) (input : Input g n root),root.q=(q:ℤ) ∧
      input.F=FieldIncidences.evaluation f v ∧ input.F'=FieldIncidences.evaluation f w ∧
      input.h=FifthSourceUnit.step Q r v ∧ input.h'=FifthSourceUnit.step Q r w ∧
      ((q=1 ∧ root=FifthSourcePairCase.ownRoot g n) ∨
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val) := by
    rcases cond with eq|⟨pr,low⟩
    · let root := FifthSourcePairCase.ownRoot g n
      let x := FieldIncidences.evaluation f v
      let y := FieldIncidences.evaluation f w
      have bp : 0<g.b := bv ▸ Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt vv.below)
      have Bp : 0<g.B := bw ▸ Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt ww.below)
      let input : Input g n root := ⟨bp,Bp,x,y,FifthSourceUnit.step Q r v,FifthSourceUnit.step Q r w,
        stepPositive vv,stepPositive ww,x,y,by
          simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.left,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous],by
          simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.right,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous]⟩
      exact ⟨root,input,by rw [eq];rfl,rfl,rfl,rfl,rfl,Or.inl ⟨eq,rfl⟩⟩
    · letI : Fact q.Prime := ⟨pr⟩
      have admiss := phase.resolve_left pr.ne_one
      obtain ⟨root,input,rq,ev,ew,hv',hw',base⟩ := FifthChildAnyModulus.commonRootInput f
        (yc.trans_le low) s admiss vv ww g left right
      exact ⟨root,input,rq,ev,ew,hv',hw',Or.inr base⟩
  obtain ⟨root,input,rq,ev,ew,hv',hw',base⟩ := anchor
  let K := MainInternalSpectralPair.price g n root
  have kp : 0<K := div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root))) (PhysicalPairOmission.angles g n).1
  have kcap := FifthChildPairAtSearch.period vv ww ne g root av bv aw bw
  have qpos : 1≤(root.q.natAbs:ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr root.qpos.ne')
  have bound : K≤8*(V:ℝ)^2 := kcap.trans (div_le_self (by positivity) qpos)
  exact ⟨g,root,input,left,right,gs,gV,rq,ev,ew,hv',hw',base,
    fun P Pp cap=>cost q p P Q r qp pp Pp qhi cap hQ hr s v hv K kp bound,
    fun P Pp cap=>cost q p P Q r qp pp Pp qhi cap hQ hr s w hw K kp bound⟩

end AuxiliaryPhysicalPair
#print axioms AuxiliaryPhysicalPair.actual
