module

public import LateAuxiliaryIncomingBudget
public import LateAuxiliaryIncomingEnergy

@[expose] public section

/-! Astra 6.2. A bad child on the same original field costs the actual
reciprocal-weighted incidence from a complete parent octave or one fixed tag. -/
noncomputable section
namespace LateAuxiliaryIncomingDebit
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryIncomingBudget
open LateAuxiliaryIncomingEnergy (count)
open LateAuxiliaryProjectionReference (weightedReference)
open AuxiliaryIncomingReferenceBudget (band)
open OriginalMainCalibration (Mode)
open AuxiliaryChildDebit (Mask childMass masked massNonneg)
open MainParentChildIncidences (tapeForm)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 10500000
set_option maxRecDepth 24000

def incidence {n q : ℕ} (j N : ℕ) (R : Row) (p l t : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  if Q∣N then 0 else
  (FieldIncidences.X (tapeForm Q r (f Q r) xs)
    (AuxiliaryActualIncidence.carrier p (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r)
    (childAt j R N) l t q s.val:ℝ)

def bandIncidence {n q : ℕ} (j N : ℕ) (R : Row) (k : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  ∑l∈band k,∑t∈range l,parentWeight j R N l*incidence j N R 1 l t f Q r s xs

def taggedIncidence {n q : ℕ} (j N : ℕ) (R : Row) (p : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  sourceWeight j R N p*incidence j N R p 1 0 f Q r s xs

theorem bandPoint {j N n q Q r k : ℕ} [Fact q.Prime] {R : Row} (hk : k∈active j R N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (s : ZMod q) (xs : List (Option ℤ)) (ad : admissible q Q r s) :
    bandIncidence j N R k f Q r s xs≤weight j R N k*count 1 f (mode j R N k).ask Q r s xs := by
  let V:=widthAt j R N
  let M:=fieldHeight j N
  let y:=baseCut j N
  let S:=AuxiliaryActualIncidence.carrier 1 y M V Q r
  let F:=tapeForm Q r (f Q r) xs
  let L:=weight j R N k
  let U:=fun (l t : ℕ)=>(FieldIncidences.X F S (2^exponent j R N) l t q s.val:ℝ)
  rw [bandIncidence]
  by_cases fails : Q∣N
  · simp only [incidence,if_pos fails,mul_zero,sum_const_zero,count,LateAuxiliaryCountDecomposition.hits,
      le_refl]
  rw [mode,dif_pos hk]
  have wgt : ∀l∈CompleteBandMoment.band (2^k),(1:ℝ)≤(1:ℝ) ∧ (1:ℝ)≤(1:ℝ) :=
    fun _ _=>⟨le_rfl, le_rfl⟩
  have I := AuxiliaryActualIncidence.bandBound (n:=n) (q:=q) (p:=1) (y:=y) (M:=M) (V:=V)
    (Q:=Q) (r:=r) zero_lt_one (f Q r) xs s ad (fun _=>1) (edges hk).1 (edges hk).2 wgt (fun _=>True)
  simp only [Finset.filter_true,one_mul] at I
  have input : ∑l∈band k,∑t∈range l,U l t≤
      count 1 f (Mode.octave (ω0:=zero_lt_one) (2^k) (fun _=>1) (edges hk).1 (edges hk).2 wgt).ask Q r s xs := by
    simpa only [U,count,LateAuxiliaryCountDecomposition.hits,LateAuxiliaryPhysicalCentre.points,if_neg fails] using! I
  calc
    _ ≤ ∑l∈band k,∑t∈range l,L*U l t := by
      apply sum_le_sum
      intro l hl
      apply sum_le_sum
      intro t _
      rw [incidence,if_neg fails,←alphabetEq]
      exact mul_le_mul_of_nonneg_right (weightCap hl) (Nat.cast_nonneg _)
    _ = L*(∑l∈band k,∑t∈range l,U l t) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left input (weightNonneg j R N k)

theorem sourcePoint {j N n q Q r p : ℕ} [Fact q.Prime] {R : Row}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (s : ZMod q) (xs : List (Option ℤ)) (ad : admissible q Q r s)
    (w0 : 0≤sourceWeight j R N p) :
    taggedIncidence j N R p f Q r s xs≤
      sourceWeight j R N p*count p f (.ordinary (e:=exponent j R N)) Q r s xs := by
  unfold taggedIncidence
  apply mul_le_mul_of_nonneg_left _ w0
  by_cases bad : Q∣N
  · simp only [incidence,count,LateAuxiliaryCountDecomposition.hits,if_pos bad,le_refl]
  have g := AuxiliaryActualIncidence.sourceBound (p:=p) (y:=baseCut j N) (M:=fieldHeight j N)
    (V:=widthAt j R N) (e:=exponent j R N) (f Q r) xs s ad (fun _=>True)
  rw [incidence,if_neg bad,←alphabetEq,count,LateAuxiliaryCountDecomposition.hits,if_neg bad]
  simpa only [Finset.filter_true,LateAuxiliaryPhysicalCentre.points] using g

theorem incompatible {j N n q p Q r : ℕ} [Fact q.Prime] {R : Row}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (s : ZMod q) (xs : List (Option ℤ)) (ad : admissible q Q r s)
    (div : q∣p) :
    taggedIncidence j N R p f Q r s xs=0 := by
  unfold taggedIncidence
  have I (Y : ℕ) :
      FieldIncidences.X (tapeForm Q r (f Q r) xs)
        (AuxiliaryActualIncidence.carrier p (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r) Y 1 0 q s.val=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have pw := (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).1
    have parent := (mem_filter.mp hv).2
    have rational := (AuxiliaryActualIncidence.pointIff s ad v).mpr ⟨pw,parent.1,parent.2.1⟩
    rw [AuxiliaryActualIncidence.dividingTagEmpty s ad div] at rational
    exact Finset.notMem_empty _ rational
  rw [incidence,I]
  simp only [Nat.cast_zero,ite_self,mul_zero]

def price (N q : ℕ) := (1000:ℝ)*c*(D N)^(132:ℝ)/(q:ℝ)

theorem maskedRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(n q : ℕ) [Fact q.Prime],n+2=fieldDegree j N → baseCut j N≤q → q≤childAt j R N →
    (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (bad : Mask q),
    let M:=fieldHeight j N
    let f:=base.form
    let u:=AuxiliaryActualRootLaw.sampler N large
    let μ:=markedMean u M f (q:=q)
    let E:=childMass (M:=M) u f bad
    (R.source=false → ∀k∈active j R N,
      μ (fun Q r s xs=>if bad Q r s xs then bandIncidence j N R k f Q r s xs else 0)≤price N q*sqrt E) ∧
    (R.source=true → ∀p : ℕ,p.Prime → p≤parentAt j R N → N.Coprime p →
      μ (fun Q r s xs=>if bad Q r s xs then taggedIncidence j N R p f Q r s xs else 0)≤price N q*sqrt E) := by
  filter_upwards [LateAuxiliaryIncomingBudget.price rh late row,LateAuxiliaryIncomingEnergy.original rh grh late row,
    LateAuxiliaryExecutedSchedule.widths late,geometry] with N prices energy fits geo
  intro n q inst deg qlo qhi rough B₂ irr mon bd base large bad M f u μ E
  have qp : q.Prime := Fact.out
  have T := prices q qlo qhi
  have high : q≤parentAt j R N := qhi.trans (fits R row).2.2.2.2.le
  constructor
  · intro internal k hk
    let o:=mode j R N k
    have req : requests j R N q 1 := by simp only [requests,internal,Bool.false_eq_true,if_false,true_and];exact high
    obtain ⟨p0,energy⟩:=energy n q 1 deg (by decide) (Nat.coprime_one_left _) (Nat.coprime_one_right _) qlo
      req rough B₂ irr mon bd base large o
    have a := masked u f bad (bandIncidence j N R k f) (count 1 f o.ask) p0.le (weightNonneg j R N k)
      (fun _ _ _ _ s xs m=>bandPoint hk f s xs m.1) energy
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.1 internal k hk) (by norm_num : (0:ℝ)≤125)) (sqrt_nonneg E)
    exact a.trans (bound.trans_eq (by unfold price;ring))
  · intro source p pr pc cop
    have zeroCost : 0≤price N q*sqrt E :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) cp.le)
        (rpow_nonneg (zero_le_one.trans geo.1) _)) (Nat.cast_nonneg q)) (sqrt_nonneg _)
    by_cases same : q=p
    · refine (orderedOnMarks u M f _ (fun _ _ (_ : ZMod q) _=>0) ?_).trans ?_
      · intro Q _ r _ s xs adm
        rw [incompatible f s xs adm.1 (same ▸ dvd_refl p)]
        split <;> exact le_rfl
      · rw [AuxiliaryChildDebit.zeroOnMarks]
        exact zeroCost
    have copq : p.Coprime q := (Nat.coprime_primes pr qp).mpr (Ne.symm same)
    have req : requests j R N q p := by simp only [requests,source,if_true];exact ⟨pc,qhi⟩
    let o:Mode (parentExp j R N) (exponent j R N) 1 zero_lt_one:=.ordinary
    obtain ⟨p0,e⟩:=energy n q p deg pr.pos copq cop qlo req rough B₂ irr mon bd base large o
    obtain ⟨wpos,wcap⟩:=T.2 source p pr.pos pc
    have nn : 0≤sourceWeight j R N p := div_nonneg zero_le_one wpos.le
    have a := masked u f bad (taggedIncidence j N R p f) (count p f o.ask) p0.le nn
      (fun _ _ _ _ s xs m=>sourcePoint f s xs m.1 nn) e
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wcap (by norm_num : (0:ℝ)≤125)) (sqrt_nonneg E)
    exact a.trans (bound.trans_eq (by unfold price;ring))

end LateAuxiliaryIncomingDebit
set_option linter.hashCommand false in
#print axioms LateAuxiliaryIncomingDebit.maskedRows
