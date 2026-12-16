module

public import LateInternalCrossMark
public import LateInternalOctaveNormalization
import all AuxiliaryDenominatorBand

@[expose] public section

/-! Astra 6.2. The reciprocal own-parent weight times the exact incoming
denominator-weighted scale of a complete rounded internal octave. -/
noncomputable section
namespace LateInternalOctaveBudget
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile LateInternalOctaveNormalization
open FifthIncomingNormalization (M y)
open LateInternalDenominator (edge)
open FixedContentBand PhysicalPointTest
open LateInternalReferenceBudget (K Kp)
open AuxiliaryOuterReferences (Site)
open scoped Classical Topology BigOperators
open private allowedOne from AuxiliaryDenominatorBand
set_option maxHeartbeats 9500000
set_option maxRecDepth 25000

private theorem perParent (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ e,eligible k N e → ∀ (p : ℕ),p.Prime → 2^lower k N≤p → p≤2^e →
      0<LateInternalOctaveNormalization.anchor k N e p := by
  apply LateInternalProfile.uniform (LateInternalProfile.live late)
  intro e₀ ok
  filter_upwards [LateInternalReferenceBudget.selected rh grh late e₀ ok 1 zero_lt_one] with N atE
  intro p pp pl ph
  exact (atE p .ordinary pp pl ph).1

private theorem harmonic (P : ℕ) (P0 : 0<P) : (∑ p∈CompleteBandMoment.band P,1/(p:ℝ))≤1 := by
  have pos : 0<(P:ℝ) := Nat.cast_pos.mpr P0
  have bound (p : ℕ) (hp : p∈CompleteBandMoment.band P) : P<p :=
    (mem_Ioc.mp (mem_filter.mp hp).1).1
  have nc : (CompleteBandMoment.band P).card≤P := by
    change ((Ioc P (2*P)).filter Nat.Prime).card≤P
    exact (card_filter_le _ _).trans ((Nat.card_Ioc _ _).trans_le (by omega))
  calc
    _ ≤ ∑ _p∈CompleteBandMoment.band P,1/(P:ℝ) := sum_le_sum (fun p hp=>
      div_le_div_of_nonneg_left zero_le_one pos (Nat.cast_le.mpr (bound p hp).le))
    _ = ((CompleteBandMoment.band P).card:ℝ)/P := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := (div_le_one pos).mpr (Nat.cast_le.mpr nc)

private theorem upperScale {q y M V : ℕ} (qp : q.Prime) (Mp : 0<M) (w : ℕ→ℝ) {v : ℝ} (vn : 0≤v)
    (bound : ∀b∈childDenominatorsAt q V,w b≤v) :
    NativeWeightedPooledCentre.scale q M (childNumerators q y M V) (childDenominatorsAt q V) w≤
      2*(childReference q y M V*v) := by
  let U:=childNumerators q y M V
  let B:=childDenominatorsAt q V
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have MR : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have sr : (∑b∈B,w b)≤(B.card:ℝ)*v := by
    have h:=sum_le_sum (s:=B) bound
    simpa only [sum_const,nsmul_eq_mul] using h
  have qt : (q:ℝ)/q.totient≤2 := by
    apply (div_le_iff₀ qT).mpr
    rw [Nat.totient_prime qp,Nat.cast_sub (Nat.succ_le_of_lt qp.pos),Nat.cast_one]
    have h : (2:ℝ)≤q := Nat.cast_le.mpr qp.two_le
    linarith only [h]
  have m0 : 0≤childReference q y M V := by unfold childReference;positivity
  calc
    _ ≤ ((B.card:ℝ)*v)*((U.card:ℝ)/q.totient)/M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sr (div_nonneg (Nat.cast_nonneg _) qT.le)) MR.le
    _ = ((q:ℝ)/q.totient)*(childReference q y M V*v) := by
      unfold childReference
      dsimp only [U,B]
      field_simp [qR.ne',qT.ne',MR.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right qt (mul_nonneg m0 vn)

theorem budget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (e q P : ℕ),eligible k N e →
      q.Prime → 2^lower k N≤q → q≤2^cut k N e →
      ∀ (bot : 2^cut k N e≤P) (top : 2*P≤2^e),
      weight k N e P*LateInternalReferenceBudget.scale k N e q (mode bot top).ask≤(D N)^(23:ℝ)/(q:ℝ) := by
  filter_upwards [LateInternalCrossMark.divided rh late,LateInternalOctaveNormalization.populationRatio rh late,
    perParent rh grh late,LateInternalDenominatorSpread.acrossParent rh late,LateInternalProfile.actual late,
    LateInternalRational.referenceFloor late rh,FifthIncomingPooledBudget.parentDenominatorLower rh,
    MainInternalRational.baseTop.eventually_ge_atTop 4,(Dtop.eventually_ge_atTop (8*K)),geometry]
    with N divided populationBound anchorPositive spread profile refFloor fields base huge geo
  intro e q P ok qp qB qY bot top
  let V := width k N e
  let B := childDenominatorsAt q V
  let m := population k N e q
  let U := CompleteBandMoment.band P
  let S := LateInternalReferenceBudget.scale k N e q (mode bot top).ask
  let W := (D N)^(22:ℝ)
  have W0:0≤W := rpow_nonneg (zero_le_one.trans geo.1) _
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have v0 : 0<M N := (by decide : 0<32).trans_le fields.1
  have P0 : 0<P := (Nat.pow_pos (by decide : 0<2)).trans_le bot
  have step := (profile e ok).1
  have qE := qY.trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) step)
  have nextBase : lower k N≤cut k N e := le_max_left _ _
  have q4 : 4≤q :=
    base.trans ((Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (NativeLateMainIncoming.baseMonotone late N)).trans qB)
  have member (p : ℕ) (hp : p∈U) : P<p ∧ p≤2*P ∧ p.Prime :=
    ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,(mem_Ioc.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have bdata (p : ℕ) (hp : p∈U) : 2^lower k N≤p ∧ p≤2^e :=
    ⟨((Nat.pow_le_pow_right (by decide : (0:ℕ)<2) nextBase).trans bot).trans (member p hp).1.le,
      (member p hp).2.1.trans top⟩
  have per (l : ℕ) (hl : l∈U) :
      (1/((l:ℝ)*ownReference k N e l))*S≤(D N)^(23:ℝ)/(q:ℝ) := by
    let d:=anchor k N e l
    let L:=population k N e l
    let G:=K*W*d
    have lp := (member l hl).2.2
    obtain ⟨lB,lE⟩ := bdata l hl
    have lR : 0<(l:ℝ) := Nat.cast_pos.mpr lp.pos
    have d0 : 0<d := anchorPositive e ok l lp lB lE
    have L0 : 0<L := (exp_pos _).trans_le (refFloor e l ok.1 ok.2 lp lB lE)
    have nn : 0≤G:=mul_nonneg (mul_nonneg Kp.le W0) d0.le
    have box : 0<V:=Nat.pow_pos (by decide)
    have hh : 0<M N*V := Nat.mul_pos v0 box
    let site (b : ℕ) (lb : (V:ℝ)/2≤b) (ub : b≤V) : Site (M N) V :=
      ⟨M N*V,b,0,hh,
        (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)).trans_eq
          (Nat.cast_mul _ _).symm,le_rfl,lb,ub,le_rfl,zero_le_one⟩
    let right := site V (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
    have point (b : ℕ) (hb : b∈B) :
        LateInternalBandReference.weight k N e q (mode bot top).ask b≤G := by
      have bV : b∈childDenominators V := (mem_filter.mp hb).1
      have bL : (V:ℝ)/2≤b := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        (by exact_mod_cast (show V≤b*2 by have h:=(denominatorData bV).2.1;omega))
      let left := site b bL (denominatorLe bV)
      have cross (p : ℕ) (hp : p∈U) :
          FixedContentBand.dens (cut k N e) ⌊edge k N e q b⌋₊ p≤G := by
        have pp := (member p hp).2.2.pos
        have pe := (bdata p hp).2
        have pl : p≤2*l := (member p hp).2.1.trans (Nat.mul_le_mul_left 2 (member l hl).1.le)
        have ll : l≤2*p := (member l hl).2.1.trans (Nat.mul_le_mul_left 2 (member p hp).1.le)
        have a:=spread e q p right left ok.1 ok.2 step qp.pos qE pp pe
        have b := divided e p l q ok pp pe lp.pos lE pl ll q4 qY
        exact a.trans ((mul_le_mul_of_nonneg_left b Kp.le).trans_eq (by dsimp only [G,W,d,anchor,LateInternalCrossMark.density,K];ring))
      have term : LateInternalBandReference.weight k N e q (mode bot top).ask b=
          ∑p∈U,FixedContentBand.dens (cut k N e) ⌊edge k N e q b⌋₊ p/(p:ℝ) := by
        simp only [LateInternalBandReference.weight,mode,OriginalMainCalibration.Mode.ask,
          PhysicalPointTest.ref,allowedOne,ScalarContentBounds.reference,one_mul,U]
      rw [term]
      have s := sum_le_sum (s:=U) (fun p hp=>div_le_div_of_nonneg_right (cross p hp) (Nat.cast_nonneg p : (0:ℝ)≤p))
      exact s.trans ((by simp only [mul_sum,mul_one_div] : (∑p∈U,G/(p:ℝ))=G*(∑p∈U,1/(p:ℝ))).le.trans
        (mul_le_of_le_one_right nn (harmonic P P0)))
    have size : S≤2*(m*G) := upperScale qp v0 _ nn point
    have pos : 0<(l:ℝ)*ownReference k N e l := mul_pos lR (mul_pos L0 d0)
    apply (le_div_iff₀ qR).mpr
    calc
      _ ≤ ((1/((l:ℝ)*ownReference k N e l))*(2*(m*G)))*(q:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size (div_nonneg zero_le_one pos.le)) qR.le
      _ = (2*((q:ℝ)*m)*G)/((l:ℝ)*ownReference k N e l) := by ring
      _ ≤ (2*(4*(l:ℝ)*L)*G)/((l:ℝ)*ownReference k N e l) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (populationBound e l q ok lp lB lE qp.pos) (by norm_num)) nn) pos.le
      _ = 8*K*W := by
        change _/((l:ℝ)*(L*d))=_
        dsimp only [G]
        field_simp [lR.ne',L0.ne',d0.ne'] <;> ring
      _ ≤ (D N)^(23:ℝ) := by
        have a := mul_le_mul_of_nonneg_right huge W0
        rw [show (23:ℝ)=1+22 by norm_num,rpow_add (zero_lt_one.trans_le geo.1),rpow_one]
        exact a
  have hit : weight k N e P∈insert 0 (U.image (fun l : ℕ=>1/((l:ℝ)*ownReference k N e l))) :=
    max'_mem _ _
  rcases mem_insert.mp hit with h|h
  · rw [h,zero_mul]
    exact div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) qR.le
  · obtain ⟨l,hl,el⟩ := mem_image.mp h
    rw [←el]
    exact per l hl

end LateInternalOctaveBudget
