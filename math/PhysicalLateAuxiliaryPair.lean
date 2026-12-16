module

public import PhysicalLateAuxiliarySpectrum
public import PhysicalAuxiliaryLatticeTail

@[expose] public section

/-! Astra 6.2. The actual simultaneous plane and root for two sites on any generated auxiliary row, with the paid determinant. -/
noncomputable section
namespace PhysicalLateAuxiliaryPair
open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open FifthOwnRationalPopulation (rootScale workScale)
open OriginalUniformSignedScales (levelY)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open Finset
open scoped Topology Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 3600000
theorem actual {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q p n Q r : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
    requests j R N q p → n+2=fieldDegree j N → Q∈fieldPrimes (fieldHeight j N) → r∈offsets (fieldHeight j N) →
    ∀(s : ZMod q), (q=1 ∨ admissible q Q r s) → ∀f : FieldIncidences.Form (n+2),
    let P := AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r s
    ∀v∈P,∀w∈P,v≠w → ∃(g : Geometry) (root : Root g n) (input : Input g n root),
      (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
      g.σ=(noise N:ℝ) ∧ g.width=(widthAt j R N:ℝ) ∧ root.q=(q:ℤ) ∧
      input.F=FieldIncidences.evaluation f v ∧ input.F'=FieldIncidences.evaluation f w ∧
      input.h=FifthSourceUnit.step Q r v ∧ input.h'=FifthSourceUnit.step Q r w ∧
      ((q=1 ∧ root=FifthSourcePairCase.ownRoot g n) ∨
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val) ∧
      (∀P : ℕ,0<P → P≤alphabet mainD 2048 N →
        (workScale N+rootScale N*levelY (exponent j R N))/10≤15*log (AuxiliaryPointDensity.radius (du j) N q Q r v)-
          33*log (((FifthSourceUnit.step Q r v).natAbs:ℝ)*MainInternalSpectralPair.price g n root)-15*log (P:ℝ)) ∧
      (∀P : ℕ,0<P → P≤alphabet mainD 2048 N →
        (workScale N+rootScale N*levelY (exponent j R N))/10≤15*log (AuxiliaryPointDensity.radius (du j) N q Q r w)-
          33*log (((FifthSourceUnit.step Q r w).natAbs:ℝ)*MainInternalSpectralPair.price g n root)-15*log (P:ℝ)) := by
  let m:=LateAuxiliaryRows.all late R row
  obtain ⟨bp,dp,_⟩:=scalePos late R
  have wp:= (bp.trans_le m.childLower).trans m.room
  filter_upwards [PhysicalLateAuxiliarySpectrum.priced late row,PhysicalAuxiliaryLatticeTail.flat (du j) R.width dp wp,
    requestCaps late row,(AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2]
    with N cost noiseBound caps yc
  intro q p n Q r pp cond req _ hQ hr s phase f P v hv w hw ne
  let M := fieldHeight j N
  let V := widthAt j R N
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

end PhysicalLateAuxiliaryPair
#print axioms PhysicalLateAuxiliaryPair.actual
