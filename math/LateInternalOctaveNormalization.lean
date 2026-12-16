module

public import LateInternalReferenceBudget
public import MainNativeBandCalibration

@[expose] public section

/-! Astra 6.2. Exact parent normalization and rational population
comparison at every eligible rounded internal depth. -/
noncomputable section
namespace LateInternalOctaveNormalization
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule LateInternalGeometry LateInternalEndpoint LateInternalProfile
open FifthIncomingNormalization (M y)
open LateInternalDenominator (edge)
open OriginalMainCalibration (Mode)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 23000

def population (k N e p : ℕ) : ℝ := childReference p (y N) (M N) (width k N e)

def anchor (k N e p : ℕ) : ℝ :=
  FixedContentBand.dens (cut k N e) ⌊edge k N e p (width k N e)⌋₊ 1

def ownReference (k N e p : ℕ) : ℝ := population k N e p*anchor k N e p

def weight (k N e P : ℕ) : ℝ :=
  (insert 0 ((CompleteBandMoment.band P).image (fun p : ℕ=>1/((p:ℝ)*ownReference k N e p)))).max'
    (insert_nonempty _ _)

def mode {k N e P : ℕ} (bot : 2^cut k N e≤P) (top : 2*P≤2^e) :
    Mode e (cut k N e) 1 zero_lt_one :=
  .octave P (fun _=>1) bot top (fun _ _=>⟨le_rfl,le_rfl⟩)

theorem weightNonneg (k N e P : ℕ) : 0≤weight k N e P :=
  le_max' _ _ (mem_insert_self _ _)

theorem weightDominates {k N e P p : ℕ} (hp : p∈CompleteBandMoment.band P) :
    1/((p:ℝ)*ownReference k N e p)≤weight k N e P := by
  let f := fun l : ℕ => 1/((l:ℝ)*ownReference k N e l)
  have member : f p∈(CompleteBandMoment.band P).image f := mem_image_of_mem f hp
  unfold weight
  exact le_max' (insert 0 ((CompleteBandMoment.band P).image f)) (f p) (mem_insert_of_mem member)

theorem populationRatio (rh : RiemannHypothesis) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(e p q : ℕ),eligible k N e →
      p.Prime → 2^lower k N≤p → p≤2^e → 0<q →
        (q:ℝ)*population k N e q≤4*(p:ℝ)*population k N e p := by
  filter_upwards [LateInternalRational.afterDeletion late rh,LateInternalRational.referenceFloor late rh,
    LateInternalGeometry.reserveReady late,MainInternalRational.baseTop.eventually_ge_atTop 32,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N num floor ready base fields
  intro e l q ok lp lbnd le qp
  let V := width k N e
  let W := M N
  let A := fun d => ((childNumerators d (y N) W V).card:ℝ)
  let B := fun d => ((childDenominatorsAt d V).card:ℝ)
  let A₀ := (FifthOwnRationalPopulation.nums (y N) W V 1).card
  let B₁ := (FifthOwnRationalPopulation.dens V).card
  have mono := NativeLateMainIncoming.baseMonotone late N
  have vl : 2^FifthWindowCase.baseBits N≤V := (Nat.pow_le_pow_right (by decide) mono).trans
    (Nat.pow_le_pow_right (by decide) (LateInternalRational.baseFits ok.1))
  have vh : V≤width k N (topBits N) := widthMonotone k N (ok.2.trans ready.2.2.2.2.1)
  have v32 : 32≤V := base.trans vl
  have numq : A q≤(A₀:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    simp only [childNumerators,SmoothDenominatorMarginal.numerators,mem_filter] at hn
    simp only [A₀,FifthOwnRationalPopulation.nums,FifthIncoming.tagNumerators,mul_one,
      SmoothDenominatorMarginal.numerators,mem_filter]
    exact ⟨hn.1,hn.2.1,by simp⟩
  have numl : (A₀:ℝ)/2≤A l := (num V l v32 vh lp ((Nat.pow_le_pow_right (by decide) mono).trans lbnd)).1
  have denq : B q≤(B₁:ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have lm : 0<childReference l (y N) W V := (exp_pos _).trans_le (floor e l ok.1 ok.2 lp lbnd le)
  have er := FifthActiveRational.denominatorErase (V:=V) lp
  have b1 : 1≤(childDenominatorsAt l V).card := by
    by_contra! h
    have z := Nat.eq_zero_of_le_zero (by omega : (childDenominatorsAt l V).card≤0)
    simp only [childReference,z,Nat.cast_zero,mul_zero,zero_div,lt_self_iff_false] at lm
  have bHalf : B₁≤2*(childDenominatorsAt l V).card := by
    rw [er] at b1 ⊢
    by_cases inSet : l∈FifthOwnRationalPopulation.dens V
    · have eq := Finset.card_erase_of_mem inSet
      dsimp only [B₁]
      omega
    · rw [Finset.erase_eq_of_notMem inSet]
      omega
  have denl : (B₁:ℝ)/2≤B l := by
    have h : (B₁:ℝ)≤2*B l := by dsimp only [B]; exact_mod_cast bHalf
    linarith only [h]
  have prod : A q*B q≤(2*A l)*(2*B l) := mul_le_mul
    (numq.trans (by linarith only [numl])) (denq.trans (by linarith only [denl]))
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have Wp : 0<(W:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le fields.1)
  have form (r : ℕ) (hr : 0<r) : (r:ℝ)*population k N e r=(A r*B r)/(W:ℝ) := by
    change (r:ℝ)*(A r*B r/(r*(W:ℝ)))=_
    field_simp [(Nat.cast_pos.mpr hr : (0:ℝ)<r).ne',Wp.ne']
  rw [mul_assoc,form q qp,form l lp.pos]
  exact (div_le_div_of_nonneg_right prod Wp.le).trans_eq (by ring)

end LateInternalOctaveNormalization
