module

public import NativeLateMainRealizedFloor
public import AcceptedCountTransfer

@[expose] public section

/-! Astra 6.2. Condition the same actual late-main ordinary count on setup
without spending the population cardinality in its relative mean. -/
noncomputable section
namespace NativeLateMainAcceptedFloor
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (timeTop)
open NativeLateMainSchedule (childCeiling)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainProjection (points)
open NativeLateMainFibre (original unitGuard)
open NativeLateMainRealizedFloor (originalMean range)
open PhysicalLateMainObservation (observed)
open OriginalFieldLaw FiniteExpectation
open FifthIncomingPublic (BaseFamily)
open PhysicalAcceptedMoments (accept)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open MainPrivateGenusLimit (Rough)
open scoped Topology Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option linter.hashCommand false
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def relative (N : ℕ) : ℝ := 2/lowerConstant*exp (-H N)

theorem small : ∀ᶠ N : ℕ in atTop,exp (-(2*H N))≤1/2 ∧ relative N≤1/9 := by
  have c := lowerConstant_pos
  filter_upwards [timeTop.eventually_ge_atTop (max 2 (log (18/lowerConstant)))] with N h
  have h₁ := (le_max_left _ _).trans h
  have h₂ := (le_max_right _ _).trans h
  have first : 2≤exp (2*H N) := by linarith only [add_one_le_exp (2*H N),h₁]
  have second : 18/lowerConstant≤exp (H N) :=
    (exp_log (div_pos (by norm_num) c)).symm.le.trans (exp_le_exp.mpr h₂)
  refine ⟨?_,?_⟩
  · rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) first
  · unfold relative
    rw [exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_left second (by norm_num : (0:ℝ)≤1/9)
    convert h using 1
    ring

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(i : Fin 5) (s n : ℕ),Bands N i s → n+2=mainDegree N →
    (∀p : ℕ,p.Prime → p≤2*lowEdge s → ¬p∣N) → ∀q : Incoming k N,q.val≤childCeiling k N i →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀base : BaseFamily N n (M N) B₂,∀(large : 64≤N.size) (Q r : ℕ),Q∈fieldPrimes (M N) →
      r∈offsets (M N) → IsUnit (Q:ZMod N) → ∀t : ZMod q.val,admissible q.val Q r t →
    let f := base.form Q r
    let P := original k N Q r large f t
    let A := accept (N:=N) Q r f
    let Z := observed k N i s Q r t f
    let nG := ((points k N i s q.val Q r t).card:ℝ)
    let μ := P.mean Z
    let ν := (conditioned P A).mean Z
    q.val.Coprime N ∧ 1/2≤P.prob A ∧ 0≤μ ∧
    |ν-μ|≤relative N*μ ∧ 8/9*μ≤ν ∧
    (μ=0 ↔ nG=0) ∧ (ν=0 ↔ nG=0) := by
  filter_upwards [originalMean rh grh late,unitGuard late 2 (by norm_num),small] with N floors unit shrunk
  intro inst odd rough i s n band deg restricted q qc B₂ irr mon bd base large Q r hQ hr hUnit t ht f P A Z nG μ ν
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have bound := floors i s n band deg restricted q qc irr mon bd base large Q r hQ hr hUnit t ht
  have muFloor : lowerConstant*exp (-H N)*nG≤μ := bound.2.2.1
  obtain ⟨cop,debt⟩ := unit odd rough n deg q base large Q r hQ hr hUnit t ht
  have loss : 1-P.prob A≤exp (-(2*H N)) := debt
  have ap : (1:ℝ)/2≤P.prob A := by linarith only [loss,shrunk.1]
  have word (x) : 0≤Z x ∧ Z x≤nG := range i s f t x
  have k0 : 0≤nG := Nat.cast_nonneg _
  have μ0 : 0≤μ := P.mean_nonneg (fun x _=>(word x).1)
  have μU : μ≤nG := (P.mono (g:=fun _=>nG) (fun x _=>(word x).2)).trans_eq (P.mean_const _)
  have ν0 : 0≤ν := (conditioned P A).mean_nonneg (fun x _=>(word x).1)
  have νU : ν≤nG := ((conditioned P A).mono (g:=fun _=>nG) (fun x _=>(word x).2)).trans_eq ((conditioned P A).mean_const _)
  have move := (AcceptedCountTransfer.shift P A Z (fun x _=>(word x).1) (fun x _=>(word x).2)).trans
    (mul_le_mul_of_nonneg_right loss k0)
  have half := mul_le_mul_of_nonneg_right ap (abs_nonneg (ν-μ))
  have delta : |ν-μ|≤2*exp (-(2*H N))*nG := by linarith only [move,half]
  have c0 := lowerConstant_pos
  have e0 : 0≤relative N := mul_nonneg (div_nonneg (by norm_num) c0.le) (exp_pos _).le
  have step : |ν-μ|≤relative N*μ := delta.trans (calc
    _ = relative N*((lowerConstant*exp (-H N))*nG) := by
      unfold relative
      rw [show -(2*H N)=-H N+ -H N by ring,exp_add]
      field_simp [c0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left muFloor e0)
  have νL : 8/9*μ≤ν := by
    have p := (abs_le.mp step).1
    have s := mul_le_mul_of_nonneg_right shrunk.2 μ0
    linarith only [p,s]
  refine ⟨cop,ap,μ0,step,νL,?_,?_⟩
  · constructor
    · intro z
      have a : lowerConstant*exp (-H N)*nG≤0 := z ▸ muFloor
      exact le_antisymm (nonpos_of_mul_nonpos_right a (mul_pos c0 (exp_pos _))) k0
    · intro z
      exact le_antisymm (z ▸ μU) μ0
  · constructor
    · intro z
      have a : (8/9:ℝ)*μ≤0 := z ▸ νL
      have muZ : μ=0 := le_antisymm (nonpos_of_mul_nonpos_right a (by norm_num)) μ0
      have b : lowerConstant*exp (-H N)*nG≤0 := muZ ▸ muFloor
      exact le_antisymm (nonpos_of_mul_nonpos_right b (mul_pos c0 (exp_pos _))) k0
    · intro z
      exact le_antisymm (z ▸ νU) ν0

end NativeLateMainAcceptedFloor
set_option linter.hashCommand false in
#print axioms NativeLateMainAcceptedFloor.actual
