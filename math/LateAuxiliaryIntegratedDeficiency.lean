module

public import LateAuxiliaryDeficientRatio

@[expose] public section

/-! Astra 6.2. Integrate the realized conditional ratio on precisely
the original deficient rational labels. The accepted debit keeps the
actual setup acceptance likelihood on each such label. -/
noncomputable section
namespace LateAuxiliaryIntegratedDeficiency
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryRealizedFloor
open LateAuxiliaryDeficientRatio
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalFieldLaw FiniteExpectation PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open PhysicalAuxiliaryCountLaw (tape)
open PhysicalAcceptedMoments (accept)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 11200000
set_option maxRecDepth 26000

def coefficient : ℝ := 1+2/lowerConstant

def bad {j : ℕ} {r : Row} {N q : ℕ} (p Q : ℕ) (t : ℕ×ZMod q) : ℝ :=
  AuxiliaryActualRationalLaw.failures q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q t

def failedOriginal {j : ℕ} {r : Row} {N n q : ℕ} (p Q : ℕ) (t : ℕ×ZMod q)
    (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (o : Request (exponent j r N)) : ℝ :=
  let P := tape (Q:=Q) (r:=t.1) N jp f t.2
  let Z := hitsOnWord p Q t.1 t.2 f o
  bad (j:=j) (r:=r) (N:=N) p Q t*|second P Z-1|

def failedAccepted {j : ℕ} {r : Row} {N n q : ℕ} [NeZero N] (p Q : ℕ) (t : ℕ×ZMod q)
    (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (o : Request (exponent j r N)) : ℝ :=
  let P := tape (Q:=Q) (r:=t.1) N jp f t.2
  let A := accept (N:=N) Q t.1 f
  let Z := hitsOnWord p Q t.1 t.2 f o
  bad (j:=j) (r:=r) (N:=N) p Q t*(P.prob A*|second (conditioned P A) Z-1|)

private theorem badNonneg {j : ℕ} {r : Row} {N q : ℕ} (p Q : ℕ) (t : ℕ×ZMod q) :
    0≤bad (j:=j) (r:=r) (N:=N) p Q t := by
  unfold bad AuxiliaryActualRationalLaw.failures
  split <;> norm_num

private theorem integral {j : ℕ} {r : Row} {N q p : ℕ} [NeZero q]
    (m0 : 0<reference j r N q p) (F : ℕ→(ℕ×ZMod q)→ℝ)
    (cap : ∀Q∈fieldPrimes (fieldHeight j N),∀t∈labels q (fieldHeight j N) Q,
      F Q t≤price j N (reference j r N q p))
    (small : avg q (fieldHeight j N) (bad (j:=j) (r:=r) (N:=N) p)≤
      16*(exp ((reserve j/2)*H N)/reference j r N q p)) :
    avg q (fieldHeight j N) (fun Q t=>bad (j:=j) (r:=r) (N:=N) p Q t*F Q t)≤
      16*coefficient*exp (-(reserve j/2)*H N) := by
  let m := reference j r N q p
  let M := fieldHeight j N
  let B := bad (j:=j) (r:=r) (N:=N) (q:=q) p
  let C := price j N m
  have c0 : 0≤coefficient := by unfold coefficient;exact add_nonneg zero_le_one (div_nonneg (by norm_num) lowerConstant_pos.le)
  have C0 : 0≤C := mul_nonneg (mul_nonneg c0 m0.le) (exp_pos _).le
  have b := avgMono (q:=q) (M:=M) (f:=fun Q t=>B Q t*F Q t) (g:=fun Q t=>C*B Q t)
    (fun Q hQ t ht=>(mul_le_mul_of_nonneg_left (cap Q hQ t ht) (badNonneg p Q t)).trans_eq (mul_comm _ _))
  rw [avgScale] at b
  apply b.trans ((mul_le_mul_of_nonneg_left small C0).trans_eq ?_)
  calc
    C*(16*(exp ((reserve j/2)*H N)/m)) =
        16*coefficient*(exp ((reserve j/2)*H N)*exp (-(reserve j*H N))) := by
      dsimp only [C,LateAuxiliaryDeficientRatio.price,coefficient]
      field_simp [show m ≠ 0 from m0.ne'] <;> ring
    _ = _ := by rw [←exp_add];congr 2;ring

theorem raw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → p.Coprime q → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀jp : 0<N.size,
      avg q (fieldHeight j N) (fun Q t=>failedOriginal p Q t jp (base.form Q t.1) o.ask)≤
        16*coefficient*exp (-(reserve j/2)*H N) := by
  filter_upwards [LateAuxiliaryDeficientFibre.prospective rh grh late row,
    LateAuxiliaryDeficientRatio.original rh grh late row ω ω0,
    LateAuxiliaryWeightedProjection.mLower rh late row] with N small point reserve
  intro n q p inst deg pp pq tag kind req rough F mon irr bd base o jp
  have m0 := (exp_pos _).trans_le (reserve q p pp kind req)
  let G := fun Q (t : ℕ×ZMod q)=>
    |second (tape (Q:=Q) (r:=t.1) N jp (base.form Q t.1) t.2)
      (hitsOnWord p Q t.1 t.2 (base.form Q t.1) o.ask)-1|
  apply integral (j:=j) (r:=r) (N:=N) (q:=q) (p:=p) m0 G _ (small q p pp pq kind req)
  intro Q hQ t ht
  have ha := (mem_product.mp (mem_filter.mp ht).1).1
  have ad : q=1 ∨ admissible q Q t.1 t.2 := by
    rcases kind with e|⟨pr,_⟩
    · exact Or.inl e
    · letI : Fact q.Prime := ⟨pr⟩
      exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
  exact point n q p deg pp tag kind req rough F mon irr bd base o Q hQ t.1 ha t.2 ad jp

theorem rawAccepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → p.Coprime q → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀jp : 0<N.size,
      avg q (fieldHeight j N) (fun Q t=>failedAccepted p Q t jp (base.form Q t.1) o.ask)≤
        16*coefficient*exp (-(reserve j/2)*H N) := by
  filter_upwards [LateAuxiliaryDeficientFibre.prospective rh grh late row,
    LateAuxiliaryDeficientRatio.accepted rh grh late row ω ω0,
    LateAuxiliaryWeightedProjection.mLower rh late row] with N small point reserve
  intro nz odd main n q p inst deg pp pq tag kind req rough F mon irr bd base o jp
  have m0 := (exp_pos _).trans_le (reserve q p pp kind req)
  let G := fun Q (t : ℕ×ZMod q)=>
    let P := tape (Q:=Q) (r:=t.1) N jp (base.form Q t.1) t.2
    let A := accept (N:=N) Q t.1 (base.form Q t.1)
    let Z := hitsOnWord p Q t.1 t.2 (base.form Q t.1) o.ask
    P.prob A*|second (conditioned P A) Z-1|
  apply integral (j:=j) (r:=r) (N:=N) (q:=q) (p:=p) m0 G _ (small q p pp pq kind req)
  intro Q hQ t ht
  have ha := (mem_product.mp (mem_filter.mp ht).1).1
  have ad : q=1 ∨ admissible q Q t.1 t.2 := by
    rcases kind with e|⟨pr,_⟩
    · exact Or.inl e
    · letI : Fact q.Prime := ⟨pr⟩
      exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
  let P := tape (Q:=Q) (r:=t.1) N jp (base.form Q t.1) t.2
  let A := accept (N:=N) Q t.1 (base.form Q t.1)
  let Z := hitsOnWord p Q t.1 t.2 (base.form Q t.1) o.ask
  have p1 : P.prob A≤1 := (P.mono (g:=fun _=>1) (fun x _=>by change (if A x then 1 else 0)≤(1:ℝ);split <;> norm_num)).trans_eq
    (P.mean_const 1)
  change P.prob A*|second (conditioned P A) Z-1|≤_
  exact (mul_le_of_le_one_left (abs_nonneg _) p1).trans
    (point odd main n q p deg pp tag kind req rough F mon irr bd base o Q hQ t.1 ha t.2 ad jp)

end LateAuxiliaryIntegratedDeficiency
#print axioms LateAuxiliaryIntegratedDeficiency.raw
#print axioms LateAuxiliaryIntegratedDeficiency.rawAccepted
