module

public import PhysicalLateMainSourceBounds
public import FifthChildAnyModulus

@[expose] public section

/-! Astra 6.2. One simultaneous root and affine determinant for two genuine sites, including the unmarked source. -/
noncomputable section
namespace PhysicalPointPair
open IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open scoped Classical

theorem simultaneous {n q y M V Q r : ℕ} (s : ZMod q) (f : FieldIncidences.Form (n+2))
    {v w : ℕ×ℕ} (vv : PointData q y M V Q r s v) (ww : PointData q y M V Q r s w) (ne : v≠w)
    (cond : q=1 ∨ q.Prime ∧ 2<q) (phase : q=1 ∨ admissible q Q r s)
    {σ : ℝ} (sp : 1≤σ) (flat : GaussianFibres.thetaError (σ/(Real.sqrt 6*(V:ℝ)^2))<1) :
    ∃(g : Geometry) (root : Root g n) (input : Input g n root),
      (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
      g.σ=σ ∧ g.width=(V:ℝ) ∧ root.q=(q:ℤ) ∧
      input.F=FieldIncidences.evaluation f v ∧ input.F'=FieldIncidences.evaluation f w ∧
      input.h=FifthSourceUnit.step Q r v ∧ input.h'=FifthSourceUnit.step Q r w ∧
      ((q=1 ∧ root=FifthSourcePairCase.ownRoot g n) ∨
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val) ∧
      0<MainInternalSpectralPair.price g n root ∧ MainInternalSpectralPair.price g n root≤8*(V:ℝ)^2:=by
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww ne sp flat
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
        low s admiss vv ww g left right
      exact ⟨root,input,rq,ev,ew,hv',hw',Or.inr base⟩
  obtain ⟨root,input,rq,ev,ew,hv',hw',base⟩ := anchor
  let K := MainInternalSpectralPair.price g n root
  have kp : 0<K := div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root))) (PhysicalPairOmission.angles g n).1
  have kcap := FifthChildPairAtSearch.period vv ww ne g root av bv aw bw
  have qpos : 1≤(root.q.natAbs:ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr root.qpos.ne')
  have bound : K≤8*(V:ℝ)^2 := kcap.trans (div_le_self (by positivity) qpos)
  exact ⟨g,root,input,left,right,gs,gV,rq,ev,ew,hv',hw',base,kp,bound⟩
end PhysicalPointPair
#print axioms PhysicalPointPair.simultaneous
