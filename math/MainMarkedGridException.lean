module

public import MainOriginalCountExcess
public import MainExceptionalCountMoment

@[expose] public section

/-! Astra 6.2. The complement of the rational population and close-pair
tests on the original finite marked law, before any parent is inspected. -/
noncomputable section
namespace MainMarkedGridException
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

def bad (N e q Q r : ℕ) [NeZero q] (s : ZMod q) : Prop :=
  let V:=internalWidth N e
  let m:=childReference q (y N) (M N) V
  deficient q (y N) (M N) V Q r s ∨
    m^2/Real.sqrt (ShortDescent.angleBins N:ℝ)<MainInternalRationalGrid.slopeClose N e q Q r s

def constant : ℝ := 1+3*(13*(2*(1048577:ℝ)^2+2))

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q : ℕ) [Fact q.Prime], n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    2^baseBits N≤q → q≤2^e →
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    markedMean (originalSampler N large sp) (M N) f
      (fun Q r s _ => if bad N e q Q r s then 1 else 0) ≤ constant*(D N)^(-8*B N) := by
  filter_upwards [OriginalMainWeightedAggregate.rationalPrices rh grh,
    MainExceptionalDensity.originalExponential rh grh,MainInternalRational.referenceFloor rh,
    OriginalWeightedExcess.meshPrices 16 0 1 (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.exponentialReserve 8 0 (969/1000) (by norm_num) (by norm_num) (by norm_num),
    OriginalMainNearTape.transfer,baseTop.eventually_ge_atTop 3,IntegerInputScales.geometry] with
    N rational deficientProb floor mesh reserve tape base3 geo
  intro n e q prime deg elo ehi qlo qhi large sp f
  let u := originalSampler N large sp
  let V := internalWidth N e
  let m := childReference q (y N) (M N) V
  let J : ℝ := (ShortDescent.angleBins N:ℝ)
  let c := 13*(2*(1048577:ℝ)^2+2)
  let near := MainInternalRationalGrid.slopeClose N e q
  let g := fun Q r s => if m^2/sqrt J<near Q r s then (1:ℝ) else 0
  let a := fun Q r s => if deficient q (y N) (M N) V Q r s then (1:ℝ) else 0
  have jp : 0<J := Nat.cast_pos.mpr mesh.1
  have mp : 0<m := (exp_pos _).trans_le (floor e q elo ehi prime.out qlo qhi)
  have dp := zero_lt_one.trans_le geo.1
  have near0 (Q r : ℕ) (s : ZMod q) : 0≤near Q r s := Nat.cast_nonneg _
  have rp := (rational e q elo ehi prime.out qlo qhi).2.2
  have gz (Q r : ℕ) (s : ZMod q) : 0≤g Q r s := by dsimp only [g]; split <;> norm_num
  have cg : FifthChildRationalGrid.markedMean q (M N) g ≤ c/sqrt J := by
    have cg := FifthChildRationalGrid.markedMono q (M N) g (fun Q r s=>(sqrt J/m^2)*near Q r s) (by
      intro Q _ r _ s _
      dsimp only [g]
      split
      · rename_i h
        have h' := (div_lt_iff₀ (sqrt_pos.mpr jp)).mp h
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (sq_pos_of_pos mp)).mpr (by linarith only [h'])
      · exact mul_nonneg (div_nonneg (sqrt_nonneg _) (sq_nonneg _)) (near0 _ _ _))
    rw [FifthChildRationalGrid.markedScale] at cg
    apply cg.trans
    calc
      _ ≤ (sqrt J/m^2)*(c*m^2/J) := mul_le_mul_of_nonneg_left rp (div_nonneg (sqrt_nonneg _) (sq_nonneg _))
      _ = c/sqrt J := by
        have ident : sqrt J/J=1/sqrt J := (div_eq_div_iff jp.ne' (sqrt_pos.mpr jp).ne').mpr (by rw [←pow_two,Real.sq_sqrt jp.le,one_mul])
        calc
          _ = c*(sqrt J/J) := by field_simp [mp.ne',jp.ne'] <;> ring
          _ = _ := by rw [ident]; ring
  have root (Q : ℕ) (_ : Q∈fieldPrimes (M N)) (r : ℕ) (_ : r∈offsets (M N)) (s : ZMod q)
      (hs : admissible q Q r s) :
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) E ∧
      (q:ℝ)*finiteMass N.size (ShortScorePhysicalWidth.sigma N) E≤3 := by
    have t := tape n q Q r deg ((by decide : 2<3).trans_le (base3.trans qlo))
      (qhi.trans (Nat.pow_le_pow_right (by decide) ehi)) (f Q r) s hs (fun _=>0) (by simp)
    exact ⟨(div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr prime.out.pos))).trans_le t.1,t.2.1⟩
  have gm := (MainOriginalCountExcess.rationalOnMarks large sp f g gz root).trans
    (mul_le_mul_of_nonneg_left cg (by norm_num))
  have denom : 1/sqrt J≤(D N)^(-8*B N) := by
    have a : 1/J≤(D N)^(-16*B N) := by simpa only [add_zero,neg_mul] using! mesh.2.1
    have sq : (1/sqrt J)^2≤((D N)^(-8*B N))^2 := by
      rw [div_pow,one_pow,Real.sq_sqrt jp.le,←Real.rpow_mul_natCast dp.le]
      convert a using 2; ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq sq (rpow_nonneg dp.le _))
  have res : exp (-(969/1000:ℝ)*H N)≤(D N)^(-8*B N) := by simpa only [add_zero,neg_mul] using reserve
  have am := (deficientProb e q n elo ehi qlo qhi deg large sp f).trans res
  have split : markedMean u (M N) f (fun Q r s _=>if bad N e q Q r s then (1:ℝ) else 0) ≤
      markedMean u (M N) f (fun Q r s _ => a Q r s) + markedMean u (M N) f (fun Q r s _=>g Q r s) := by
    rw [←addOnMarks]
    apply orderedOnMarks
    intro Q _ r _ s xs _
    have hb : bad N e q Q r s ↔ deficient q (y N) (M N) V Q r s ∨ m^2/sqrt J<near Q r s := Iff.rfl
    by_cases h : deficient q (y N) (M N) V Q r s <;> by_cases k : m^2/sqrt J<near Q r s <;>
      simp [hb,a,g,h,k]
  apply split.trans
  have c0 : 0≤3*c := by dsimp only [c]; norm_num
  have price : 3*(c/sqrt J)≤(3*c)*(D N)^(-8*B N) := by
    convert mul_le_mul_of_nonneg_left denom c0 using 1; ring
  exact (add_le_add am (gm.trans price)).trans_eq (by dsimp only [constant,c]; ring)

end MainMarkedGridException
#print axioms MainMarkedGridException.original
