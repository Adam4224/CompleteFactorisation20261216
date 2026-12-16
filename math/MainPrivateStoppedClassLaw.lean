module

public import MainPhysicalPrivateQuota
public import MainPrivateStoppedDriver

@[expose] public section

/-! Astra 6.2. The shared-class quota and the stopped screen use
the same quadratic order, canonical forms, and completed physical law. -/
noncomputable section
namespace MainPrivateStoppedClassLaw
open Finset Real
open KalaiClassLaw KalaiCompositeRow KalaiPhysicalFilter MainPrivateSharedDraw
open MainPrivateStoppedDriver MainPrivateScreenRepresented
open scoped Classical BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

private theorem discriminant : disc (u*v) = -3*(u:ℤ)*(v:ℤ) := by
  dsimp [disc]
  push_cast
  ring

private def transport {d e : ℤ} [IsDomain (Zsqrtd d)] [IsDomain (Zsqrtd e)] (h : d=e) :
    ClassGroup (Zsqrtd d) ≃* ClassGroup (Zsqrtd e) := by
  subst e
  exact MulEquiv.refl _

private theorem transport_class {d e : ℤ} [IsDomain (Zsqrtd d)] [IsDomain (Zsqrtd e)]
    (h : d=e) (dneg : d<0) (eneg : e<0) (x : KalaiAcceptedIdeal.Accepted d) :
    transport h (KalaiClassSurjectivity.reduced_classes dneg x) =
      KalaiClassSurjectivity.reduced_classes eneg ((Equiv.cast (congrArg KalaiAcceptedIdeal.Accepted h)) x) := by
  subst e
  rfl

private def toComposite [IsDomain (Zsqrtd (disc (u*v)))] :
    MainPrivateSharedDraw.G (u*v) ≃* Classes u v := transport discriminant

private theorem composite_class [IsDomain (Zsqrtd (disc (u*v)))] (x : Reduced (u*v)) :
    toComposite (classMap positive x) = (classEquiv (u := u) (v := v)) x := by
  apply transport_class
  have hu : 0<(u:ℤ) := Int.natCast_pos.mpr ((by decide : 0<2).trans (Fact.out : 2<u))
  have hv : 0<(v:ℤ) := Int.natCast_pos.mpr ((by decide : 0<2).trans (Fact.out : 2<v))
  nlinarith only [mul_pos hu hv]

theorem endpoint_eq [IsDomain (Zsqrtd (disc (u*v)))] (I T : Reduced (u*v)) :
    (classMap positive).symm (classMap positive I*(classMap positive T)^2) =
      (classEquiv (u := u) (v := v)).symm (classEquiv I*(classEquiv T)^2) := by
  apply (classEquiv (u := u) (v := v)).injective
  simp only [←composite_class,Equiv.apply_symm_apply,map_mul,map_pow]

def singleMass {k : ℕ} (hK : cap (u*v)≤2^k) (event : Classes u v → Prop) : ℝ :=
  ∑ c : Classes u v, if event c then
    ∑' j : ℕ, (1-physicalAcceptMass hK)^j*physicalPairMass hK (classEquiv.symm c) else 0

theorem mass_reduced {k : ℕ} (hK : cap (u*v)≤2^k) (S : Finset (Reduced (u*v))) :
    singleMass hK (fun c : Classes u v => classEquiv.symm c∈S) = formMass hK S := by
  classical
  rw [exactMass positive hK]
  unfold singleMass
  simp_rw [(completed_physical_pair positive hK _).tsum_eq]
  have e := Fintype.sum_equiv (classEquiv (u := u) (v := v)).symm
    (fun c : Classes u v => if classEquiv.symm c∈S then 1/(Fintype.card (Reduced (u*v)):ℝ) else 0)
    (fun x : Reduced (u*v) => if x∈S then 1/(Fintype.card (Reduced (u*v)):ℝ) else 0)
    (fun _ => rfl)
  rw [e,←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one_div]

def GoodShared (S : Finset (Reduced (u*v))) (I : Classes u v) : Prop :=
  letI := MainFivePrivateClasses.quadraticDomain (positive (u := u) (v := v))
  letI := finiteClasses (positive (u := u) (v := v))
  classEquiv.symm I∈good positive S

theorem stopped_pitch {k : ℕ} (hK : cap (u*v)≤2^k)
    (S : Finset (Reduced (u*v))) (η : ℝ)
    (fit : ¬MainPhysicalPrivateQuota.misses positive hK S η) :
    exp (-(η*IntegerInputScales.H (u*v)))≤singleMass hK (GoodShared S) ∧
    ∀ I : Classes u v,GoodShared S I →
      exp (-((1077/1375+η)*IntegerInputScales.H (u*v)))≤
        singleMass hK (fun T : Classes u v => classEquiv.symm (I*T^2)∈S) := by
  letI := MainFivePrivateClasses.quadraticDomain (positive (u := u) (v := v))
  letI := finiteClasses (positive (u := u) (v := v))
  constructor
  · change _ ≤ singleMass hK (fun c : Classes u v => classEquiv.symm c∈good positive S)
    rw [mass_reduced]
    exact le_of_not_gt (fun h => fit (Or.inl h))
  · intro I hi
    have cond (T : Classes u v) :
        classEquiv.symm (I*T^2)∈S ↔
        classEquiv.symm T∈rows positive S (classEquiv.symm I) := by
      rw [rowTest,endpoint_eq,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    have prob : singleMass hK (fun T : Classes u v => classEquiv.symm (I*T^2)∈S)
        = formMass hK (rows positive S (classEquiv.symm I)) := by
      rw [←mass_reduced]
      unfold singleMass
      apply sum_congr rfl
      intro T _
      by_cases h : classEquiv.symm (I*T^2)∈S
      · simp only [if_pos h,if_pos ((cond T).mp h)]
      · simp only [if_neg h,if_neg (fun q => h ((cond T).mpr q))]
    rw [prob]
    exact le_of_not_gt (fun low => fit (Or.inr ⟨classEquiv.symm I,hi,low⟩))

theorem covered_canonical {mask : PrivateWindowPopulations.Mask (u*v)}
    (covered : ∀ z∈PrivateWindowMinimum.represented mask,CleanNorm (u*v) z.a)
    (I T : Classes u v) (good : classEquiv.symm (I*T^2)∈PrivateWindowMinimum.represented mask) :
    CleanNorm (u*v) (canonical (I*T^2)).norm := by
  rw [canonical_norm]
  exact covered _ good

end MainPrivateStoppedClassLaw
