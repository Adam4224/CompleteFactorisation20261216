module

public import LateAuxiliaryRootLaw
public import AuxiliaryCompletedLaw

@[expose] public section

/-! Astra 6.2. Exhaustion mass of the exact finite coefficient sampler on a limiting row. -/
noncomputable section
namespace PhysicalLateAuxiliaryMissing
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic GaussianFibres ActualFieldDegree
open AuxiliaryPrintedScales LateAuxiliarySchedule
open AuxiliaryFiniteTransfer (finite ideal)
open AuxiliaryCompletedLaw (missing missingRoot)
open AuxiliarySquareExpansion (mass)
open scoped Classical BigOperators Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 3800000
theorem missingSmall {idx : ℕ} (late : 12≤ idx) :
    ∀ᶠ N : ℕ in atTop,∀(n q Q r : ℕ),n+2=fieldDegree idx N → q≤alphabet mainD 2048 N →
    (q=1 ∨ q.Prime ∧ 2<q) →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q), (q=1 ∨ admissible q Q r s) →
    missing (Q:=Q) (r:=r) N f s≤exp (-OriginalMainScalarBad.rate N) := by
  filter_upwards [LateAuxiliaryRootLaw.finite late,LateAuxiliaryRootLaw.guards late,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),IntegerInputScales.schedule 2,geometry]
    with N transfer guard precision sched geo
  intro n q Q r deg cap cond f s phase
  by_cases eq : q=1
  · subst q
    have data := (transfer n 1 Q r deg cap cond f s phase (fun _=>1) (by simp)).2.2
    have idealOne : ideal (Q:=Q) (r:=r) N f s (fun _=>1)=1 := by
      change FibreWeights.mean (CoefficientLaw.raw (noise N:ℝ)) (fun _ : Fin (n+2)→ℤ=>1)=1
      unfold FibreWeights.mean
      simp only [mul_one]
      have sp : (1:ℝ)≤noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
      have total : 0<∑'c : Fin (n+2)→ℤ,CoefficientLaw.raw (noise N:ℝ) c :=
        FibreWeights.positive (CoefficientLaw.summable sp) (fun c=>(exp_pos _).le)
          (j := fun _=>0) (exp_pos _)
      exact div_self total.ne'
    rw [idealOne] at data
    have pos : 0<(1:ℕ) := by decide
    have loss := precision 1 pos (guard 1 pos cap).2.2.1 (exp (-H N)) (by rw [neg_mul,one_mul])
    have p := rpow_le_one_of_one_le_of_nonpos geo.1 (by
      have b := sched.2.2.2.2.1
      linarith only [b] : -8*B N≤0)
    have fix : (exp (-H N))^2≤exp (-OriginalMainScalarBad.rate N) := by
      have L1 : 1≤L N := by linarith only [sched.2.1]
      have P := (pow_le_pow_right₀ L1 (by decide : 12≤16)).trans sched.2.2.2.2.2.2.1
      have Q : 0≤(L N)^12 := pow_nonneg (zero_le_one.trans L1) _
      rw [pow_two,←exp_add,exp_le_exp]
      dsimp only [OriginalMainScalarBad.rate]
      linarith only [P,Q]
    have v := (abs_le.mp data).1
    have cost : missing (Q:=Q) (r:=r) N f s≤16*((1:ℕ):ℝ)*exp (-(N.size:ℝ)^10) := by
      unfold missing
      linarith only [v]
    exact cost.trans (loss.trans ((mul_le_of_le_one_right (sq_nonneg _) p).trans fix))
  · have qpos : 0<q := (cond.resolve_left eq).1.pos
    have mp : 0<mass (Q:=Q) (r:=r) N f s :=
      (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qpos))).trans_le
        (transfer n q Q r deg cap cond f s phase (fun _=>0) (by simp)).1
    rw [missingRoot f s eq mp]
    exact (exp_pos _).le


end PhysicalLateAuxiliaryMissing
#print axioms PhysicalLateAuxiliaryMissing.missingSmall
