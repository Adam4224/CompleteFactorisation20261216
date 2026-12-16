module

public import LateInternalOctaveBudget
import all LateInternalOctaveBudget

@[expose] public section

/-! Astra 6.2. Compare the ordinary deterministic count scale to the
canonical own reference used in the late reciprocal parent weights. -/
noncomputable section
namespace LateInternalOrdinaryReference
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile LateInternalOctaveNormalization
open FifthIncomingNormalization (M y)
open OriginalMainCalibration (Mode)
open LateInternalReferenceBudget (K Kp)
open scoped Classical Topology
open private upperScale from LateInternalOctaveBudget
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000

theorem comparable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (e : ℕ),eligible k N e → ∀ (p : ℕ),p.Prime → 2^lower k N≤p → p≤2^e →
      let o : Mode e (cut k N e) 1 zero_lt_one := .ordinary
      let v := LateInternalReferenceBudget.scale k N e p o.ask
      let t := ownReference k N e p
      t/K≤v ∧ v≤2*K*t := by
  apply LateInternalProfile.uniform (LateInternalProfile.live late)
  intro e₀ fit
  filter_upwards [LateInternalReferenceBudget.selected rh grh late e₀ fit 1 zero_lt_one,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N bound fields
  intro p pp pl ph o v t
  let e:=e₀ N
  let d:=anchor k N e p
  let m:=population k N e p
  have mp : 0<M N := (by decide : 0<32).trans_le fields.1
  obtain ⟨d0,_,_,_,band,_⟩:=bound p o pp pl ph
  change 0<d at d0
  have kd : 0<K*d:=mul_pos Kp d0
  let w:=LateInternalBandReference.weight k N e p o.ask
  have ranges (b : ℕ) (hb : b∈childDenominatorsAt p (width k N e)) :
      d/K≤w b ∧ w b≤K*d := by
    obtain ⟨lo,hi⟩:=band b hb
    change 1/K^2≤w b/(K*d) at lo
    change w b/(K*d)≤1 at hi
    have h := (le_div_iff₀ kd).mp lo
    have e₁ : (1/K^2)*(K*d)=d/K := by field_simp [Kp.ne'] <;> ring
    rw [e₁] at h
    exact ⟨h,(div_le_one kd).mp hi⟩
  have a := PrintedMainWeightScale.scaleLower (y:=y N) pp.pos mp (div_nonneg d0.le Kp.le) w (fun b hb=>(ranges b hb).1)
  have b := upperScale (y:=y N) pp mp w kd.le (fun b hb=>(ranges b hb).2)
  change d/K*m≤v at a
  change v≤2*(m*(K*d)) at b
  constructor
  · exact (show t/K=d/K*m by dsimp only [t,ownReference,m,d,e];ring).le.trans a
  · exact b.trans_eq (by dsimp only [t,ownReference,m,d,e];ring)

end LateInternalOrdinaryReference
