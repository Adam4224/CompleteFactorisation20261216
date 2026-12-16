module

public import AuxiliaryChildDebit

@[expose] public section

/-! Astra 6.2. The actual fixed-tag and complete-octave auxiliary charges
on the same original field, with arbitrary masks and no postselection. -/
noncomputable section
namespace AuxiliarySameFieldIncoming
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open OriginalMainCalibration PhysicalPointTest
open AuxiliaryPrintedNativeMoments (hits)
open AuxiliaryActualIncidence (carrier)
open AuxiliaryIncomingReferenceBudget AuxiliaryChildDebit
open MainParentChildIncidences (tapeForm)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5400000
set_option maxRecDepth 13500

def S (R : Row) (N p Q r : ℕ) :=
  carrier p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r

def bandCount {n q : ℕ} (R : Row) (N k : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (keep : PointMask q) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :=
  let F := tapeForm Q r (f Q r) xs
  let P := (S R N 1 Q r).filter (keep Q r s xs)
  ∑l∈band k,∑t∈range l,parentCoefficient R N l*
    (FieldIncidences.X F P (2^exponent R N) l t q s.val:ℝ)

def sourceCount {n q : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (keep : PointMask q) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :=
  let F := tapeForm Q r (f Q r) xs
  let P := (S R N p Q r).filter (keep Q r s xs)
  sourceCoefficient R N p*(FieldIncidences.X F P (2^exponent R N) 1 0 q s.val:ℝ)

def constant (N q : ℕ) := 125*(4*AuxiliaryOuterBand.factor 1*(D N)^(132:ℝ)/(q:ℝ))

theorem bandOnMark {n q N k : ℕ} [Fact q.Prime] {R : Row} (hk : k∈active R N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (keep : PointMask q)
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) (ad : admissible q Q r s) :
    bandCount R N k f keep Q r s xs≤coefficient R N k*
      hits R N 1 f (mode R N k).ask Q r s (PhysicalFiniteSampler.decode (n+2) xs) := by
  have edges := bandEdges (R:=R) (N:=N) hk
  have h := AuxiliaryActualIncidence.bandBound zero_lt_one (f Q r) xs s ad (fun _=>1)
    edges.1 edges.2 (fun _ _=>⟨le_rfl,le_rfl⟩) (keep Q r s xs)
    (p:=1) (y:=alphabet mainD a N) (M:=height d N) (V:=alphabet d (value R.width) N)
  rw [mode,dif_pos hk]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (coefficientNonneg R N k))
  unfold bandCount
  simp only [mul_sum,one_mul]
  apply sum_le_sum
  intro l hl
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_right (coefficientCap hl) (Nat.cast_nonneg _)

theorem sourceDividing {n q N p : ℕ} [Fact q.Prime] {R : Row}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (keep : PointMask q)
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) (ad : admissible q Q r s) (pd : q∣p) :
    sourceCount R N p f keep Q r s xs=0 := by
  have h := AuxiliaryActualIncidence.sourceBound (e:=exponent R N) (f Q r) xs s ad (keep Q r s xs)
    (p:=p) (y:=alphabet mainD a N) (M:=height d N) (V:=alphabet d (value R.width) N)
  rw [AuxiliaryActualIncidence.dividingTagEmpty s ad pd,sum_empty] at h
  have z := le_antisymm h (Nat.cast_nonneg _)
  dsimp only [sourceCount,S]
  rw [z,mul_zero]

theorem source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (isSource : R.source=true) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=degree d N → 0<p → N.Coprime p →
    alphabet mainD a N≤q → q≤childCap R N → p≤parentCap R N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size),
    let M := height d N
    let f := base.form
    let u := AuxiliaryActualRootLaw.sampler N large
    ∀(bad : Mask q) (keep : PointMask q),
    markedMean u M f (fun Q r s xs=>if bad Q r s xs then sourceCount R N p f keep Q r s xs else 0)≤
      constant N q*sqrt (childMass (M:=M) u f bad) := by
  filter_upwards [AuxiliaryChildDebit.markedEnergy rh grh row,AuxiliaryIncomingReferenceBudget.price rh grh row,geometry]
    with N energy budget geo
  intro n q p inst deg pp tag qlo qhi pP rough B₂ mon irr bd base large M f u bad keep
  have pr : q.Prime := Fact.out
  by_cases div : q∣p
  · have b := orderedOnMarks u M f
      (fun Q r s xs=>if bad Q r s xs then sourceCount R N p f keep Q r s xs else 0) (fun _ _ _ _=>0)
            (by
        intro Q _ r _ s xs mark
        rw [sourceDividing (R:=R) (N:=N) f keep Q r s xs mark.1 div,ite_self])
    rw [zeroOnMarks] at b
    have c0 : 0≤AuxiliaryOuterBand.factor 1 := (exp_pos _).le.trans (le_max_left _ _)
    exact b.trans (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) c0) (rpow_nonneg (zero_le_one.trans geo.1) _))
      (Nat.cast_nonneg q))) (sqrt_nonneg _))
  · have pc : p.Coprime q := (pr.coprime_iff_not_dvd.mpr div).symm
    have req : requests R N q p := by simp only [requests,isSource,if_true];exact ⟨pP,qhi⟩
    let o : Mode (parentExp R N) (exponent R N) 1 zero_lt_one := .ordinary
    let Z := fun Q r (s : ZMod q) xs=>hits R N p f o.ask Q r s (PhysicalFiniteSampler.decode (n+2) xs)
    obtain ⟨t0,e⟩ := energy n q p deg pp tag pc qlo req rough B₂ mon irr bd base o large
    obtain ⟨τp,price⟩ := (budget q qlo qhi).2 isSource p pp pP
    have c0 : 0≤sourceCoefficient R N p := one_div_nonneg.mpr τp.le
    have bound := masked u f bad (sourceCount R N p f keep) Z t0 c0 (by
      intro Q _ r _ s xs mark
      exact mul_le_mul_of_nonneg_left (AuxiliaryActualIncidence.sourceBound (e:=exponent R N)
        (f Q r) xs s mark.1 (keep Q r s xs)) c0) e
    exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left price (by norm_num)) (sqrt_nonneg _))

theorem internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (isInternal : R.source=false) :
    ∀ᶠ N : ℕ in atTop,∀(n q : ℕ) [Fact q.Prime],n+2=degree d N →
    alphabet mainD a N≤q → q≤childCap R N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size),
    let M := height d N
    let f := base.form
    let u := AuxiliaryActualRootLaw.sampler N large
    ∀(bad : Mask q) (keep : ℕ→PointMask q) (J : Finset ℕ),J⊆active R N →
    markedMean u M f (fun Q r s xs=>if bad Q r s xs then
      ∑k∈J,bandCount R N k f (keep k) Q r s xs else 0)≤
      (J.card:ℝ)*constant N q*sqrt (childMass (M:=M) u f bad) := by
  filter_upwards [AuxiliaryChildDebit.markedEnergy rh grh row,AuxiliaryIncomingReferenceBudget.price rh grh row,
    rowCuts row] with N energy budget cuts
  intro n q inst deg qlo qhi rough B₂ mon irr bd base large M f u bad keep J sub
  have req : requests R N q 1 := by
    simp only [requests,isInternal,Bool.false_eq_true,if_false]
    exact ⟨True.intro,qhi.trans cuts.2⟩
  have each (k : ℕ) (hk : k∈J) :
      markedMean u M f (fun Q r s xs=>if bad Q r s xs then bandCount R N k f (keep k) Q r s xs else 0)≤
        constant N q*sqrt (childMass (M:=M) u f bad) := by
    let o := mode R N k
    let Z := fun Q r (s : ZMod q) xs=>hits R N 1 f o.ask Q r s (PhysicalFiniteSampler.decode (n+2) xs)
    obtain ⟨t0,e⟩ := energy n q 1 deg (by decide) (Nat.coprime_one_right N) (Nat.coprime_one_left q)
      qlo req rough B₂ mon irr bd base o large
    have price := (budget q qlo qhi).1 isInternal k (sub hk)
    have bound := masked u f bad (bandCount R N k f (keep k)) Z t0 (coefficientNonneg R N k) (by
      intro Q _ r _ s xs mark
      exact bandOnMark (sub hk) f (keep k) Q r s xs mark.1) e
    exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left price (by norm_num)) (sqrt_nonneg _))
  have eq (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
      (if bad Q r s xs then ∑k∈J,bandCount R N k f (keep k) Q r s xs else 0)=
        ∑k∈J,if bad Q r s xs then bandCount R N k f (keep k) Q r s xs else 0 := by split <;> simp
  simp_rw [eq,sumOnMarks]
  exact (sum_le_sum each).trans_eq (by rw [sum_const,nsmul_eq_mul];ring)

end AuxiliarySameFieldIncoming
#print axioms AuxiliarySameFieldIncoming.source
#print axioms AuxiliarySameFieldIncoming.internal
