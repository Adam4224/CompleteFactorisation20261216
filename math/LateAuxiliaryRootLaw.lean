module

public import LateAuxiliaryLinks
public import AuxiliaryFiniteTransfer
public import AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Astra 6.2. Original marked mass and coefficient transfer at the
actual late auxiliary degree, on the unchanged finite sampling tape. -/
noncomputable section
namespace LateAuxiliaryRootLaw
open Filter Real Finset IntegerInputScales ActualFieldDegree
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryLinks
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint FifthIncoming FifthIncomingPublic
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySquareExpansion
open FifthOwnRationalPopulation (workScale workTop)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 6600000
set_option maxRecDepth 15000

theorem guards {j : ℕ} (late : 12≤j) : ∀ᶠ N : ℕ in atTop,∀q : ℕ,
    0<q → q≤alphabet mainD 2048 N → 64≤N.size ∧ fieldDegree j N≤N.size ∧ q≤2^N.size ∧
      2≤(noise N:ℝ)/q ∧ log (1024*(fieldDegree j N:ℝ)+1024)≤Real.pi*((noise N:ℝ)/q)^2 := by
  have d0 := (scalePos late (first j)).2.1
  let d := du j
  let Dp := AuxiliaryPrintedProfile.d
  have dp0 : 0<Dp := AuxiliaryPrintedProfile.constants.1
  have h := (degFraction d d0).eventually_lt (heightScale d d0) (one_div_pos.mpr d0)
  filter_upwards [h,(AuxiliaryFieldGeometry.heightTop d d0).eventually_gt_atTop 0,
    LateAuxiliaryWindow.scales late (firstInTable j),modulusBelowField late,
    AuxiliaryGaussianTail.room 2049 (by norm_num),
    AuxiliaryTwentyReferences.compare (by norm_num [mainD] : 0<mainD) (by norm_num : (0:ℝ)<2048) dp0
      (by norm_num : (0:ℝ)<2049) (by norm_num),InputDegreeScale.sizeTop.eventually_ge_atTop 2048,
    workTop.eventually_gt_atTop 0] with N dgap hpos scales gap room enlarge big Wpos
  intro q qp cap
  let V := alphabet Dp 2049 N
  let T := (N.size:ℝ)
  let M := fieldHeight j N
  let n := fieldDegree j N
  have vpos : 0<V := Nat.pow_pos (by decide)
  have qv := cap.trans enlarge
  have sq : V≤V^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right V vpos
  have mN : M≤N := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<(2:ℕ)))).trans
    scales.2.2.2.2.2
  have qM : q≤M := (cap.trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))).trans gap.le
  have qN : q≤2^N.size := qM.trans (mN.trans (Nat.lt_size_self N).le)
  have hn : (2:ℕ)^n≤M := by
    have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr hpos
    have x := (div_lt_div_iff_of_pos_right Wpos).mp dgap
    have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply Nat.cast_le.mp ((log_le_log_iff (by positivity : 0<((2^n:ℕ):ℝ)) m0).mp ?_)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact (mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg n)).trans
      ((mul_one _).le.trans x.le)
  have dn : n≤N.size := by
    by_contra! p
    exact not_le_of_gt ((hn.trans mN).trans_lt (Nat.lt_size_self N))
      (Nat.pow_le_pow_right (by decide) p.le)
  have T0 : (2048:ℝ)≤T := by dsimp only [T];exact_mod_cast big
  have qpR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have sq6 : 1≤sqrt (6:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have qle : (q:ℝ)≤(V:ℝ)^2 := by exact_mod_cast qv.trans sq
  have cost : T≤(noise N:ℝ)/q := (le_div_iff₀ qpR).mpr (calc
    _ ≤ T*(V:ℝ)^2 := mul_le_mul_of_nonneg_left qle (Nat.cast_nonneg _)
    _ ≤ (T*sqrt 6)*(V:ℝ)^2 := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) sq6) (sq_nonneg _)
    _ ≤ _ := room)
  refine ⟨by omega,dn,qN,(by linarith only [T0] : 2≤T).trans cost,?_⟩
  have ld := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*(n:ℝ)+1024)
  have dr : (n:ℝ)≤T := Nat.cast_le.mpr dn
  have quad := mul_le_mul_of_nonneg_right T0 (Nat.cast_nonneg N.size : 0≤T)
  have ss := pow_le_pow_left₀ (Nat.cast_nonneg N.size : 0≤T) cost 2
  exact (show log (1024*(n:ℝ)+1024)≤T^2 by nlinarith only [ld,dr,quad,T0]).trans
    (ss.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))

theorem finite {j : ℕ} (late : 12≤j) : ∀ᶠ N : ℕ in atTop,∀(n q Q a : ℕ),
    n+2=fieldDegree j N → q≤alphabet mainD 2048 N → (q=1 ∨ q.Prime ∧ 2<q) →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q), (q=1 ∨ admissible q Q a s) →
    ∀F : (Fin (n+2)→ℤ)→ℝ,(∀x,|F x|≤1) →
    let μ := AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N f s
    1/(4*(q:ℝ))≤μ ∧ (q:ℝ)*μ≤3 ∧
    |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s F-
      AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=a) N f s F|≤16*(q:ℝ)*exp (-(N.size:ℝ)^10) := by
  filter_upwards [guards late] with N g
  intro n q Q a deg cap cond f s phase F hf μ
  have pp : 0<q := cond.elim (fun h=>h ▸ (by decide)) (fun h=>h.1.pos)
  obtain ⟨large,dj,qj,flat,wide⟩ := g q pp cap
  have sp : 0<noise N := Nat.pow_pos (by decide)
  rcases cond with eq|⟨prime,odd⟩
  · subst q
    simp only [μ,AuxiliarySquareExpansion.mass,AuxiliaryFiniteTransfer.finite,AuxiliaryFiniteTransfer.ideal,
      if_pos,one_mul,Nat.cast_one,mul_one]
    refine ⟨by norm_num,by norm_num,?_⟩
    exact (DyadicSearchLaw.originalSigned N.size (noise N) (n+2) large sp (deg ▸ dj) F hf).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤16) (exp_pos _).le)
  · letI : Fact q.Prime := ⟨prime⟩
    simp only [μ,AuxiliarySquareExpansion.mass,AuxiliaryFiniteTransfer.finite,AuxiliaryFiniteTransfer.ideal,
      if_neg prime.ne_one]
    exact OriginalSignedRootTape.affineRoot N.size (noise N) large sp (deg ▸ dj)
      qj odd f s (phase.resolve_left prime.ne_one) flat (deg ▸ wide) F hf

end LateAuxiliaryRootLaw
#print axioms LateAuxiliaryRootLaw.guards
#print axioms LateAuxiliaryRootLaw.finite
