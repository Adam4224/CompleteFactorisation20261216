module

public import PhysicalLateAuxiliaryProxyMoments
public import LateAuxiliaryPhysicalCentreL2

@[expose] public section

/-! Astra 6.2. Fibrewise fluctuations on the limiting row at the exact deterministic scale, including zero populations and an early factor. -/
noncomputable section
namespace PhysicalLateAuxiliaryProxyFluctuation
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic ActualFieldDegree
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryProjectionReference (weightedReference)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open AuxiliaryCompletedLaw (expectation observed)
open OriginalMainProxyConcentration (order error)
open LateAuxiliaryPhysicalCentre (siteSum)
open scoped Topology Classical BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

def observable {j N n q : ℕ} {R : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j R N)) (c : Option (Fin (n+2)→ℤ)) : ℝ :=
  if Q∣N then 0 else ∑v∈LateAuxiliaryPhysicalCentre.points (j:=j) (r:=R) (N:=N) q p Q a s,
    observed (fun x=>PhysicalLateAuxiliaryScalarTypical.proxy j N (FifthSourceUnit.step Q a v).natAbs o
      (AuxiliaryPointDensity.radius (du j) N q Q a v) (FifthChildPointCase.value q Q a f v x)) c

theorem field (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q a : ℕ) [NeZero q],n+2=fieldDegree j N → 0<p →
    (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j R N q p →
    Q∈fieldPrimes (fieldHeight j N) → a∈offsets (fieldHeight j N) →
    ∀(B₂ : Polynomial (ZMod 2)) (base : BaseFamily N n (fieldHeight j N) B₂),
    ∀s : ZMod q,(q=1 ∨ admissible q Q a s) →
    ∀o : Mode (parentExp j R N) (exponent j R N) ω ω0,∀k : ℕ,0<k → k≤order N →
    let f:=base.form Q a
    let d:=weightedReference q p o.ask
    let S:=siteSum q p Q a s o.ask
    let Z:=observable p Q a s f o.ask
    0<d ∧ expectation (Q:=Q) (r:=a) N f s (fun x=>|Z x/d-S/d|^k)≤
      3*(error N)^k*|S/d|^k:=by
  filter_upwards [PhysicalLateAuxiliaryProxyMoments.field rh grh late row ω ω0,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0] with N bound ref
  intro n q p Q a inst deg pp cond req hQ ha B₂ base s adm o k kp ku f d S Z
  have dp : 0<d:=(exp_pos _).trans_le (ref q p pp cond req o)
  refine ⟨dp,?_⟩
  let T:=LateAuxiliaryPhysicalCentre.points (j:=j) (r:=R) (N:=N) q p Q a s
  have empty (ss : S=0) (z : ∀x,Z x=0) : expectation (Q:=Q) (r:=a) N f s (fun x=>|Z x/d-S/d|^k)≤
      3*(error N)^k*|S/d|^k:=by
    simp only [ss,z,zero_div,sub_zero,abs_zero,zero_pow kp.ne',mul_zero]
    rw [AuxiliaryCompletedLaw.constant]
  by_cases bad : Q∣N
  · exact empty (if_pos bad) (fun _=>if_pos bad)
  by_cases populated : T.Nonempty
  · obtain ⟨_,sp,estimate⟩:=bound n q p Q a deg pp cond req hQ ha B₂ base s adm o k ku populated
    have s0 : 0<S:=by simpa only [S,siteSum,if_neg bad] using! sp
    have rel : expectation (Q:=Q) (r:=a) N f s (fun x=>|Z x/S-1|^k)≤3*(error N)^k:=by
      simpa only [Z,S,observable,siteSum,if_neg bad,f] using! estimate
    have eq : (fun x=>|Z x/d-S/d|^k)=(fun x=>|S/d|^k*|Z x/S-1|^k):=by
      funext x
      rw [←mul_pow,←abs_mul]
      congr 2
      field_simp [dp.ne',s0.ne'] <;> ring
    rw [eq,AuxiliaryCompletedLaw.scale]
    exact (mul_le_mul_of_nonneg_left rel (pow_nonneg (abs_nonneg _) _)).trans_eq (mul_comm _ _)
  · have emp:=not_nonempty_iff_eq_empty.mp populated
    apply empty
    · simp only [S,siteSum,if_neg bad,←show T=LateAuxiliaryPhysicalCentre.points (j:=j) (r:=R) (N:=N) q p Q a s from rfl,emp,sum_empty]
    · intro x
      simp only [Z,observable,if_neg bad,←show T=LateAuxiliaryPhysicalCentre.points (j:=j) (r:=R) (N:=N) q p Q a s from rfl,emp,sum_empty]
end PhysicalLateAuxiliaryProxyFluctuation
#print axioms PhysicalLateAuxiliaryProxyFluctuation.field
