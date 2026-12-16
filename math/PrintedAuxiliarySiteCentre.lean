module

public import PrintedAuxiliaryWeightedProjection

@[expose] public section

/-! Astra 6.2. The exact displayed auxiliary physical site sums concentrate
in mean square about the denominator-specific rational reference. -/
noncomputable section
namespace PrintedAuxiliarySiteCentre
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliaryDenominatorDensity
open PrintedAuxiliaryDenominatorReference
open PrintedAuxiliaryWeightedProjection (bias biasCap)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (workScale)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7400000
set_option maxRecDepth 17000

def points (r : Row) {N : ℕ} (q p Q a : ℕ) (s : ZMod q) :=
  AuxiliaryTaggedPoints.points q p (alphabet mainD AuxiliaryPrintedProfile.a N) (height d N) (alphabet d (value r.width) N) Q a s

def siteSum (r : Row) {N : ℕ} (q p Q a : ℕ) (s : ZMod q) (o : Request (exponent r N)) :=
  ∑v∈points r (N:=N) q p Q a s,AuxiliaryLocalCount.density N q Q a o v

def weightedSum (r : Row) {N : ℕ} (q p Q a : ℕ) (s : ZMod q) (o : Request (exponent r N)) :=
  ∑v∈points r (N:=N) q p Q a s,denominator r N q v.2 o

theorem siteCompare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) (ω η : ℝ) (ω0 : 0<ω) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests r N q p →
      ∀o : Mode (parentExp r N) (exponent r N) ω ω0,
      ∀Q∈fieldPrimes (height d N),∀a∈offsets (height d N),∀s : ZMod q,
      |siteSum r q p Q a s o.ask-weightedSum r q p Q a s o.ask|≤
        η*weightedSum r q p Q a s o.ask := by
  filter_upwards [AuxiliaryDenominatorActual.actual rh grh row ω η ω0 ep] with N sharp
  intro q p qp pp req o Q hQ a ha s
  unfold siteSum weightedSum
  rw [←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun v vm=>sharp q p qp pp req o Q hQ a ha s v vm)


def gapSq (r : Row) {N : ℕ} (q p Q a : ℕ) (s : ZMod q)
    (o : Request (exponent r N)) : ℝ :=
  (siteSum r q p Q a s o/weightedReference r N q p o-bias (height d N) Q)^2

def rationalError (N : ℕ) : ℝ :=
  2*exp (-(7/10:ℝ)*H N)+8*exp (-workScale N/16)

private theorem compare {x y b η : ℝ} (η0 : 0≤η) (b0 : 0≤b) (b2 : b≤2)
    (h : |x-y|≤η*y) :
    (x-b)^2 ≤ 16*η^2+(2+4*η^2)*(y-b)^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg (x-y)) h 2
  rw [sq_abs,mul_pow] at u
  have v : (x-b)^2≤2*(x-y)^2+2*(y-b)^2 := by nlinarith only [sq_nonneg ((x-y)-(y-b))]
  have w : y^2≤2*(y-b)^2+8 := by
    have t := pow_le_pow_left₀ b0 b2 2
    nlinarith only [sq_nonneg ((y-b)-b),t]
  have m := mul_le_mul_of_nonneg_left w (sq_nonneg η)
  nlinarith only [u,v,m,η0]

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {r : Row} (row : r∈table) (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ alphabet mainD AuxiliaryPrintedProfile.a N≤q) → requests r N q p →
      ∀o : Mode (parentExp r N) (exponent r N) ω ω0,
      avg q (height d N) (fun Q t=>gapSq r q p Q t.1 t.2 o.ask) ≤
        16*η^2+(2+4*η^2)*rationalError N := by
  have ht := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [PrintedAuxiliaryWeightedProjection.prospective rh grh row ω ω0,
    component rh grh row ω ω0,
    siteCompare rh grh row ω η ω0 ep,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall] with N raw component sites M32 Mprice
  intro q p inst pp pc cond req o
  let M := height d N
  let m := weightedReference r N q p o.ask
  have m0 : 0<m := (exp_pos _).trans_le (component q p pp cond req o)
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 Mprice)
  have h (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      gapSq r q p Q t.1 t.2 o.ask≤16*η^2+(2+4*η^2)*PrintedAuxiliaryWeightedProjection.error r q p Q o.ask t := by
    obtain ⟨a,s⟩ := t
    have ha := (mem_product.mp (mem_filter.mp ht).1).1
    let x := siteSum r q p Q a s o.ask/m
    let y := weightedSum r q p Q a s o.ask/m
    let b := bias M Q
    have wb : |x-y|≤η*y := by
      dsimp only [x,y]
      rw [←sub_div,abs_div,abs_of_pos m0,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (sites q p (NeZero.pos q) pp req o Q hQ a ha s) m0.le
    have id : PrintedAuxiliaryWeightedProjection.error r q p Q o.ask (a,s)=(y-b)^2 := by
      rfl
    rw [id]
    exact compare ep.le (biasCap M32 hQ).1 (biasCap M32 hQ).2 wb
  have z := avgMono (q:=q) (M:=M) h
  rw [avgAdd,avgScale q M (2+4*η^2) (fun Q t=>PrintedAuxiliaryWeightedProjection.error r q p Q o.ask t)] at z
  exact z.trans (add_le_add (avgConst (mul_nonneg (by norm_num) (sq_nonneg η)) env)
    (mul_le_mul_of_nonneg_left (raw q p pp pc cond req o) (by positivity)))


end PrintedAuxiliarySiteCentre
#print axioms PrintedAuxiliarySiteCentre.prospective
