module

public import LateAuxiliaryPointwise
public import LateAuxiliaryPointwiseGeometry
import all LateAuxiliaryOriginalResidual

@[expose] public section

/-! Astra 6.2. A pointwise probability bound at each geometrically good auxiliary
address, with the environment and its admissible prescribed root held fixed. -/
noncomputable section
namespace LateAuxiliaryLocalHalf
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryOriginalMoment
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryRealizedFloor LateAuxiliaryPhysicalSignedSquare
open LateAuxiliaryWeightedThin LateAuxiliaryResidualSites LateAuxiliaryResidualSquare
open LateAuxiliaryPhysicalCentre (siteSum points)
open OriginalMainCalibration (Mode)
open PhysicalPointTest PhysicalAuxiliaryCountLaw
open AuxiliaryCompletedLaw (observed)
open FifthOwnRationalPopulation (mesh)
open private nonnegPrices from LateAuxiliaryOriginalResidual
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 23000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) (L : ℝ) (L0 : 0≤L) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(b : Polynomial (ZMod 2)),Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) b) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),¬Q∣N →
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      let M:=fieldHeight j N
      let V:=widthAt j r N
      let m:=reference j r N q p
      let y:=baseCut j N
      let nG:=count q p y M V Q (a,s)
      m/2≤nG → nG≤L*m → AuxiliaryClosePairs.count N q p y M V Q (a,s)≤L*m^2/sqrt (mesh N:ℝ) →
      let P:=tape (Q:=Q) (r:=a) N jp (base.form Q a) s
      let Z:=hitsOnWord p Q a s (base.form Q a) o.ask
      P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean Z) (Z xs))≤(D N)^(-3*B N)/2 := by
  let U:=2*capFactor*L
  let C:=(2*capFactor)^2*L
  let R:=LateAuxiliaryTailAtFibre.residualPrice
  let K:=3+R*(U+C+U^2)
  have hcap : 0≤capFactor := (exp_pos _).le
  have U0 : 0≤U := mul_nonneg (mul_nonneg (by norm_num) hcap) L0
  have C0 : 0≤C := mul_nonneg (sq_nonneg _) L0
  have R0 : 0≤R := mul_nonneg (by norm_num : (0:ℝ)≤8192) (sq_nonneg _)
  have K0 : 0<K := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg R0 (add_nonneg (add_nonneg U0 C0) (sq_nonneg U)))
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryPointwise.prices j (2*K) (mul_pos (by norm_num) K0),LateAuxiliaryPointwiseGeometry.localCaps rh grh late row ω ω0,
    LateAuxiliaryTailAtFibre.original rh grh late row ω ω0,LateAuxiliaryResidualSquare.conditional rh grh late row ω ω0,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (LateAuxiliarySchedule.base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2,
    geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1] with N budget geo half square comp law caps qmin g bigB
  intro n q p inst deg pp tag kind req rough b irr mon bd base o Q hQ a ha alive s phase jp M V m y nG enough nodes thin P Z
  let d:=weightedReference q p o.ask
  let S:=siteSum q p Q a s o.ask
  let F:=base.form Q a
  let T:=signedOnWord p Q a s F o.ask
  let η:=(D N)^(-(7/2:ℝ)*B N)
  let J:=(mesh N:ℝ)
  have dL:=comp q p pp kind req o
  have dp : 0<d := (exp_pos _).trans_le dL
  obtain ⟨dCost,pCost,sCost,finalPrice⟩:=budget d dL
  obtain ⟨s0,sc,cc⟩:=geo q p pp kind req o Q hQ a ha alive s L L0 nodes thin
  obtain ⟨_,p0,_⟩:=nonnegPrices N (zero_le_one.trans g.1)
  have qY := (caps q p (NeZero.pos q) pp req).2.1
  have qq : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have active:=law n q Q a deg qY qq F s phase (fun _=>0) (by simp)
  have mp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N F s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos q)))).trans_le active.1
  let observable:=fun z : Option (Fin (n+2)→ℤ)=>(observed (guardedCount p Q a s F o.ask) z)^2
  have raw : P.mean (fun xs=>(T xs)^2)≤diagCost N*S+pairCost N*closeWeight q p Q o.ask (a,s)+separatedCost N*S^2 := by
    change (tape (Q:=Q) (r:=a) N jp F s).mean (fun xs=>observable (completed xs))≤_
    rw [PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=a) N jp F s mp observable,
      AuxiliaryCompletedLaw.ofZero (Q:=Q) (r:=a) N F s observable (by simp [observable,observed])]
    exact square n q p Q a deg pp tag kind req hQ ha rough b irr mon bd base s phase o
  have diag' : diagCost N*S≤η*(U*d^2) := calc
    _ ≤ (η*d)*(U*d) := mul_le_mul ((div_le_iff₀ dp).mp dCost) sc s0 (mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) dp.le)
    _ = _ := by ring
  have pair' : pairCost N*closeWeight q p Q o.ask (a,s)≤η*(C*d^2) := calc
    _ ≤ pairCost N*(C*d^2/sqrt J) := mul_le_mul_of_nonneg_left cc p0
    _ = (pairCost N/sqrt J)*(C*d^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pCost (mul_nonneg C0 (sq_nonneg _))
  have sep' : separatedCost N*S^2≤η*(U^2*d^2) := by
    rw [←mul_pow]
    exact mul_le_mul sCost (pow_le_pow_left₀ s0 sc 2) (sq_nonneg _) (rpow_nonneg (zero_le_one.trans g.1) _)
  have esq : P.mean (fun xs=>(T xs/d)^2)≤(U+C+U^2)*η := by
    have eq : (fun xs=>(T xs/d)^2)=(fun xs=>(1/d^2)*(T xs)^2) := by funext xs;ring
    rw [eq,P.mean_scale,one_div,←div_eq_inv_mul]
    apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr
    refine raw.trans ((add_le_add (add_le_add diag' pair') sep').trans_eq ?_)
    ring
  have bnd:=half n q p deg pp kind req b base o Q hQ a ha alive s phase jp enough
  have seven : (D N)^(-7*B N)≤η := rpow_le_rpow_of_exponent_le g.1 (by linarith only [bigB])
  have budget2 : K*η≤(D N)^(-3*B N)/2 := by
    have e : (2*K)*η≤(D N)^(-3*B N) := finalPrice
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((by ring : (K*η)*2=(2*K)*η).le.trans e)
  exact bnd.trans ((add_le_add (mul_le_mul_of_nonneg_left seven (by norm_num))
    (mul_le_mul_of_nonneg_left esq R0)).trans ((by dsimp only [K];ring : 3*η+R*((U+C+U^2)*η)=K*η).le.trans budget2))

end LateAuxiliaryLocalHalf
set_option linter.hashCommand false in
#print axioms LateAuxiliaryLocalHalf.original
