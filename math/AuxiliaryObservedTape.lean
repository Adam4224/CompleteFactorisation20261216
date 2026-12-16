module

public import AuxiliaryObservedHalfTail

@[expose] public section

/-! Astra 6.2. The auxiliary half-tail on the actual bounded tapes
for the marked and the unmarked requests. -/
noncomputable section
namespace AuxiliaryObservedTape
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration OriginalUniformSignedScales
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open AuxiliaryCompletedLaw (expectation observed missing)
open AuxiliaryPrintedNativeMoments (hits weight)
open AuxiliaryObservedHalfTail (indicator constant)
open MainFibreConditionalTail (fail)
open scoped Classical BigOperators Topology
set_option maxRecDepth 11000
set_option maxHeartbeats 4400000

theorem ownIndicator {n Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod 1)
    (Z : (Fin (n+2)→ℤ)→ℝ) :
    indicator (Q:=Q) (r:=r) N f s Z=
      FifthOwnFieldCount.twoSidedProbability (noise N) N.size (n+2) Z := by
  let σ := noise N
  let μ := FifthOwnFieldCount.finiteMean σ N.size (n+2) Z
  let B := fun x : Fin (n+2)→ℤ => μ/2 < |Z x-μ|
  let Y := fun x=>if B x then (1:ℝ) else 0
  let c := fail μ 0
  have left : indicator (Q:=Q) (r:=r) N f s Z=
      FifthOwnFieldCount.finiteMean σ N.size (n+2) Y+
      (1-FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun _=>1))*c := by
    unfold indicator expectation missing
    simp only [finite,if_pos rfl,observed,Option.elim]
    rfl
  rw [left]
  by_cases h : μ/2< |0-μ|
  · have eq : FifthOwnFieldCount.twoSidedProbability σ N.size (n+2) Z=
        FifthOwnFieldCount.probabilityWithExhaustion σ N.size (n+2) B := by
      unfold FifthOwnFieldCount.twoSidedProbability FifthOwnFieldCount.probabilityWithExhaustion
      apply congrArg (DyadicCoefficientDraw.tape σ N.size (n+2))
      funext xs
      by_cases ok : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
      · simp only [DyadicSearchLaw.completed,if_pos ok,B,μ]
      · simp only [DyadicSearchLaw.completed,if_neg ok,show
          FifthOwnFieldCount.finiteMean σ N.size (n+2) Z/2<
            |0-FifthOwnFieldCount.finiteMean σ N.size (n+2) Z| from h,if_true]
    rw [eq,FifthOwnFieldCount.probabilityWithExhaustionEq]
    dsimp only [FifthOwnFieldCount.completedProbability,c,fail]
    rw [if_pos h,mul_one]
    ring
  · have eq : FifthOwnFieldCount.twoSidedProbability σ N.size (n+2) Z=
        FifthOwnFieldCount.finiteMean σ N.size (n+2) Y := by
      unfold FifthOwnFieldCount.twoSidedProbability FifthOwnFieldCount.finiteMean
      apply congrArg (DyadicCoefficientDraw.tape σ N.size (n+2))
      funext xs
      by_cases ok : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
      · simp only [DyadicSearchLaw.completed,if_pos ok,Y,B,μ,FifthOwnFieldCount.finiteMean]
      · simp only [DyadicSearchLaw.completed,if_neg ok]
        change (if μ/2 < |0-μ| then (1:ℝ) else 0)=0
        exact if_neg h
    rw [eq]
    dsimp only [c,fail]
    rw [if_neg h,mul_zero,add_zero]

theorem ownAvg {N n M : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Z : ℕ→ℕ→ZMod 1→(Fin (n+2)→ℤ)→ℝ) :
    avg 1 M (fun Q t=>weight N f Q t*indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2))=
      originalMean M (fun Q r=>FifthOwnFieldCount.twoSidedProbability (noise N) N.size (n+2) (Z Q r 0)) := by
  have unfiltered (Q : ℕ) : labels 1 M Q=(offsets M) ×ˢ (univ : Finset (ZMod 1)) := by
    unfold labels
    apply filter_true_of_mem
    intro t _
    have eq : ((t.1:ZMod 1)-(Q:ZMod 1)*t.2)=1 := Subsingleton.elim _ _
    rw [eq]
    exact isUnit_one
  unfold avg originalMean
  simp only [unfiltered,weight,mass,if_pos rfl,if_true,Nat.cast_one,mul_one,one_mul,sum_product,ownIndicator]
  simp only [show ∀s : ZMod 1,s=0 from fun _=>Subsingleton.elim _ _,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,one_mul,Nat.cast_one,if_true]

theorem markedAvg {N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Z : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ)
    (positive : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,admissible q Q r s →
      0<mass (Q:=Q) (r:=r) N (f Q r) s) :
    let u := AuxiliaryActualRootLaw.sampler N large
    let μ := fun Q r (s : ZMod q)=>finite (Q:=Q) (r:=r) N (f Q r) s (Z Q r s)
    avg q M (fun Q t=>weight N f Q t*indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2))=
      markedMean u M f (fun Q r s xs =>fail (μ Q r s) (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))) ∧
    avg q M (weight (q:=q) N f)=markedMean u M f (fun _ _ (_ : ZMod q) _=>1) := by
  intro u μ
  let B := fun Q r (s : ZMod q) x=>fail (μ Q r s) (Z Q r s x)
  have adm (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      t.1∈offsets M ∧ admissible q Q t.1 t.2 :=
    ⟨(mem_product.mp (mem_filter.mp ht).1).1,sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2)⟩
  have congr₀ : ∀Q∈fieldPrimes M,∀t∈labels q M Q,
      indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2)=
      finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (B Q t.1 t.2) := by
    intro Q hQ t ht
    obtain ⟨hr,hs⟩ := adm Q t ht
    unfold indicator
    exact AuxiliaryCompletedLaw.root (f Q t.1) t.2 (Fact.out : q.Prime).ne_one (positive Q hQ t.1 hr t.2 hs) _
  have left : avg q M (fun Q t=>weight N f Q t*indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2))=
      avg q M (fun Q t=>weight N f Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (B Q t.1 t.2)) := by
    unfold avg
    congr 1
    exact sum_congr rfl (fun Q hQ=>sum_congr rfl (fun t ht=>by dsimp only; rw [congr₀ Q hQ t ht]))
  refine ⟨left.trans (AuxiliaryPrintedNativeMoments.markedTape large f B positive),?_⟩
  have one : avg q M (weight (q:=q) N f)=
      avg q M (fun Q t=>weight N f Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun _=>1)) := by
    unfold avg
    congr 1
    apply sum_congr rfl
    intro Q hQ
    apply sum_congr rfl
    intro t ht
    obtain ⟨hr,hs⟩ := adm Q t ht
    have mp := positive Q hQ t.1 hr t.2 hs
    simp only [mass,if_neg (Fact.out : q.Prime).ne_one] at mp
    simp only [finite,if_neg (Fact.out : q.Prime).ne_one,OriginalUniformBandMix.rootMeanConst _ mp,mul_one]
  exact one.trans (AuxiliaryPrintedNativeMoments.markedTape large f (fun _ _ _ _=>1) positive)

theorem rooted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    alphabet mainD a N≤q → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    ∀(large : 64≤N.size),
    let M := height d N
    let f := base.form
    let u := AuxiliaryActualRootLaw.sampler N large
    let Z := hits (q:=q) R N p f o.ask
    let μ := fun Q r (s : ZMod q)=>finite (Q:=Q) (r:=r) N (f Q r) s (Z Q r s)
    let w := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
    let raw := markedMean u M f (fun Q r s xs=>fail (μ Q r s) (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)))
    raw≤constant ω*(D N)^(-6*B N) ∧ raw/w≤(D N)^(-3*B N) := by
  filter_upwards [AuxiliaryObservedHalfTail.original rh grh row ω ω0,AuxiliaryFiniteTransfer.original row,
    requestCaps row,(AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2]
    with N law transfer caps qmin
  intro n q p inst deg pp tag pc qL req rough B₂ mon irr bd base o large M f u Z μ w raw
  have pr : q.Prime := Fact.out
  have cond : q=1 ∨ q.Prime ∧ alphabet mainD a N≤q := Or.inr ⟨pr,qL⟩
  have qY := (caps q p pr.pos pp req).2.1
  have positive (Q : ℕ) (_hQ : Q∈fieldPrimes M) (r : ℕ) (_hr : r∈offsets M) (s : ZMod q)
      (hs : admissible q Q r s) : 0<mass (Q:=Q) (r:=r) N (f Q r) s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le
      (transfer n q Q r deg qY (Or.inr ⟨pr,qmin.trans_le qL⟩) (f Q r) s
        (Or.inr hs) (fun _=>0) (by simp)).1
  have e := markedAvg large f Z positive
  have b := law n q p deg pp tag pc cond req rough B₂ mon irr bd base o
  change _≤_ ∧ _/_≤_ at b
  rwa [e.1,e.2] at b

theorem own (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=degree d N → 0<p → N.Coprime p → requests R N 1 p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let Z := hits (q:=1) R N p base.form o.ask
    originalMean M (fun Q r=>FifthOwnFieldCount.twoSidedProbability (noise N) N.size (n+2) (Z Q r 0))≤
      constant ω*(D N)^(-6*B N) := by
  filter_upwards [AuxiliaryObservedHalfTail.original rh grh row ω ω0] with N law
  intro n p deg pp tag req rough B₂ mon irr bd base o M Z
  have z := (law n 1 p deg pp tag (Nat.coprime_one_right p) (Or.inl rfl) req rough B₂ mon irr bd base o).1
  rw [←ownAvg base.form Z]
  exact z

/-- A single eventual cutoff can be used for the whole printed table. -/
theorem allRows {P : Row→ℕ→Prop} (h : ∀R∈table,∀ᶠ N : ℕ in atTop,P R N) :
    ∀ᶠ N : ℕ in atTop,∀R∈table,P R N := by
  have both := (eventually_all_finset table.toFinset).mpr (fun R hr=>h R (List.mem_toFinset.mp hr))
  simpa only [List.mem_toFinset] using both

end AuxiliaryObservedTape
#print axioms AuxiliaryObservedTape.rooted
#print axioms AuxiliaryObservedTape.own
