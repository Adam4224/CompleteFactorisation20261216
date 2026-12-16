module

public import AuxiliaryGaussianTail
public import AuxiliaryFixedCenter
public import OriginalSignedRootTape

@[expose] public section

/-! Astra 6.2. Original finite coefficient experiment in the auxiliary
degree. An unmarked request retains the incomplete-tape failure mass. -/
noncomputable section
namespace AuxiliaryFiniteTransfer
open Filter Real Finset IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open scoped Topology Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

def finite {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (F : (Fin (n+2)→ℤ)→ℝ) :=
  if q=1 then DyadicCoefficientDraw.tape (noise N) N.size (n+2) (DyadicSearchLaw.completed F)
  else OriginalSignedRootTape.finiteMean N.size (noise N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) F

def ideal {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (F : (Fin (n+2)→ℤ)→ℝ) :=
  if q=1 then FibreWeights.mean (CoefficientLaw.raw (noise N:ℝ)) F
  else FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) F

theorem guards {R : Row} (row : R∈table) : ∀ᶠ N : ℕ in atTop,∀q : ℕ,
    0<q → q≤alphabet mainD 2048 N → 64≤N.size ∧ degree d N≤N.size ∧ q≤2^N.size ∧
    2≤(noise N:ℝ)/q ∧ log (1024*(degree d N:ℝ)+1024)≤Real.pi*((noise N:ℝ)/q)^2 := by
  filter_upwards [AuxiliaryFixedCenter.scales,AuxiliarySignedScales.scales row,
    AuxiliaryGaussianTail.room 2049 (by norm_num),AuxiliaryActualBudget.space d 2049 constants.1 (by norm_num),
    AuxiliaryTwentyReferences.compare constants.2.2.1 (by norm_num : (0:ℝ)<2048) constants.1
      (by norm_num : (0:ℝ)<2049) (by norm_num),InputDegreeScale.sizeTop.eventually_ge_atTop 2048]
    with N sizes rowSizes room space enlarge big
  intro q qp cap
  let j := (N.size:ℝ)
  let V := alphabet d 2049 N
  have vpos : 0<V := Nat.pow_pos (by decide)
  have qv := cap.trans enlarge
  have sq : V≤V^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right V vpos
  have mN : height d N≤N :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<(2:ℕ)))).trans rowSizes.2.2.2.2.2.2.2
  have hdeg : degree d N<N.size := by
    by_contra! p
    exact not_le_of_gt ((sizes.1.trans mN).trans_lt (Nat.lt_size_self N))
      (Nat.pow_le_pow_right (by decide) p)
  have qN := (((qv.trans sq).trans space.1).trans mN).trans (Nat.lt_size_self N).le
  have j0 : (2048:ℝ)≤j := by dsimp only [j];exact_mod_cast big
  have qp' : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have sq6 : 1≤sqrt (6:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have qle : (q:ℝ)≤(V:ℝ)^2 := by exact_mod_cast qv.trans sq
  have cost : j≤(noise N:ℝ)/q := (le_div_iff₀ qp').mpr (calc
    j*(q:ℝ) ≤ j*(V:ℝ)^2 := mul_le_mul_of_nonneg_left qle (Nat.cast_nonneg _)
    _ ≤ (j*sqrt 6)*(V:ℝ)^2 := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) sq6) (sq_nonneg _)
    _ ≤ _ := room)
  refine ⟨by omega,hdeg.le,qN,(by linarith only [j0] : 2≤j).trans cost,?_⟩
  have ld := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*(degree d N:ℝ)+1024)
  have dr : (degree d N:ℝ)≤j := Nat.cast_le.mpr hdeg.le
  have quad := mul_le_mul_of_nonneg_right j0 (Nat.cast_nonneg N.size : 0≤j)
  have ss := pow_le_pow_left₀ (Nat.cast_nonneg N.size : 0≤j) cost 2
  exact (show log (1024*(degree d N:ℝ)+1024)≤j^2 by nlinarith only [ld,dr,quad,j0]).trans
    (ss.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))

theorem original {R : Row} (row : R∈table) : ∀ᶠ N : ℕ in atTop,∀(n q Q r : ℕ),
    n+2=degree d N → q≤alphabet mainD 2048 N → (q=1 ∨ q.Prime ∧ 2<q) →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q), (q=1 ∨ admissible q Q r s) →
    ∀F : (Fin (n+2)→ℤ)→ℝ,(∀x,|F x|≤1) →
    let mass := if q=1 then (1:ℝ) else OriginalSignedRootTape.finiteMass N.size (noise N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |finite (Q:=Q) (r:=r) N f s F-ideal (Q:=Q) (r:=r) N f s F|≤16*(q:ℝ)*exp (-(N.size:ℝ)^10) := by
  filter_upwards [guards row] with N g
  intro n q Q r deg cap cond f s phase F hf mass
  have pp : 0<q := cond.elim (fun h=>h ▸ (by decide)) (fun h=>h.1.pos)
  obtain ⟨large,dj,qj,flat,wide⟩ := g q pp cap
  have sp : 0<noise N := Nat.pow_pos (by decide)
  rcases cond with eq|⟨prime,odd⟩
  · subst q
    simp only [mass,finite,ideal,if_pos,one_mul,Nat.cast_one,mul_one]
    refine ⟨by norm_num,by norm_num,?_⟩
    exact (DyadicSearchLaw.originalSigned N.size (noise N) (n+2) large sp (deg ▸ dj) F hf).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤16) (exp_pos _).le)
  · letI : Fact q.Prime := ⟨prime⟩
    simp only [mass,finite,ideal,if_neg prime.ne_one]
    exact OriginalSignedRootTape.affineRoot N.size (noise N) large sp (deg ▸ dj)
      qj odd f s (phase.resolve_left prime.ne_one) flat (deg ▸ wide) F hf

end AuxiliaryFiniteTransfer
#print axioms AuxiliaryFiniteTransfer.guards
#print axioms AuxiliaryFiniteTransfer.original
