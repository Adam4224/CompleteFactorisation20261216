module

public import FiniteRealizedTail
public import LateAuxiliaryPhysicalSignedSquare
public import LateAuxiliaryRealizedFloor
public import PhysicalLateAuxiliaryProxyTail
public import PhysicalLateAuxiliaryJointProxy
public import LateAuxiliarySiteMeanCompare

@[expose] public section

/-! Astra 6.2. The stricter one-third realized tail on each sufficient
physical late auxiliary address. An incomplete word is read as zero. -/
noncomputable section
namespace LateAuxiliaryTailAtFibre
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryOriginalMoment OriginalFieldLaw
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryRealizedFloor LateAuxiliaryPhysicalSignedSquare
open LateAuxiliaryWeightedThin (capFactor)
open LateAuxiliaryPhysicalCentre (siteSum points)
open OriginalMainCalibration (Mode)
open OriginalMainProxyConcentration (error order)
open PhysicalPointTest PhysicalAuxiliaryCountLaw
open AuxiliaryCompletedLaw (observed)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 12800000
set_option maxRecDepth 30000

def residualPrice : ℝ := 8192*(8*capFactor)^2

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      ∀(b : Polynomial (ZMod 2)) (base : BaseFamily N n (fieldHeight j N) b)
        (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),¬Q∣N →
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      reference j r N q p/2≤count q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q (a,s) →
      let f := base.form Q a
      let P := tape (Q:=Q) (r:=a) N jp f s
      let Z := hitsOnWord p Q a s f o.ask
      let T := signedOnWord p Q a s f o.ask
      let d := weightedReference q p o.ask
      P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean Z) (Z xs))≤
        3*(D N)^(-7*B N)+residualPrice*P.mean (fun xs=>(T xs/d)^2) := by
  have bp := (scalePos late r).1
  filter_upwards [PhysicalLateAuxiliaryProxyMoments.field rh grh late row ω ω0,
    PhysicalLateAuxiliaryProxyTail.field rh grh late row ω ω0,
    LateAuxiliarySiteMeanCompare.sites rh grh late row ω ω0,
    LateAuxiliaryWeightedProjection.mLower rh late row,LateAuxiliaryProjectionReference.component rh grh late row ω ω0,
    AuxiliaryObservedHalfTail.proxyPrices,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2]
    with N moment tail cmp pop component proxyPrice law caps qmin
  intro n q p inst deg pp kind req b base o Q hQ a ha branch s phase jp enough f P Z T d
  let J := points (j:=j) (r:=r) (N:=N) q p Q a s
  let m := reference j r N q p
  let S := siteSum q p Q a s o.ask
  let U := fun xs=>PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o.ask (completed xs)
  have dL := component q p pp kind req o
  have dp : 0<d := (exp_pos _).trans_le dL
  have mp : 0<m := (exp_pos _).trans_le (pop q p pp kind req)
  have hp : (0:ℝ)<capFactor := exp_pos _
  have kpos : 0<J.card := Nat.cast_pos.mp ((half_pos mp).trans_le enough)
  have ne : J.Nonempty := card_pos.mp kpos
  have S_L : d/(8*capFactor)≤S := by
    have cap : d*(J.card:ℝ)≤4*capFactor*m*S := by
      change d*(J.card:ℝ)≤4*capFactor*m*(if Q∣N then 0 else ∑v∈J,actualDensity q Q a o.ask v)
      rw [if_neg branch,mul_sum,mul_comm d,←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun v vm=>cmp q p pp kind req o Q hQ a ha s v vm)
    have en : m/2≤(J.card:ℝ) := enough
    have e := mul_le_mul_of_nonneg_left en dp.le
    apply (div_le_iff₀ (mul_pos (by norm_num) hp)).mpr
    apply (mul_le_mul_iff_left₀ mp).mp
    linarith only [e,cap]
  have Sp : 0<S := (div_pos dp (mul_pos (by norm_num) hp)).trans_le S_L
  have mS : S=∑v∈J,actualDensity q Q a o.ask v := if_neg branch
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have qY := (caps q p (NeZero.pos q) pp req).2.1
  have root := law n q Q a deg qY qKind f s phase (fun _=>0) (by simp)
  have rootp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos q)))).trans_le root.1
  have ZUT (xs : List (Option ℤ)) : Z xs=U xs+T xs :=
    LateAuxiliaryCountDecomposition.completed p Q a s f o.ask (completed xs)
  have u := (moment n q p Q a deg pp kind req hQ ha b base s phase o 1 proxyPrice.1 ne).2.2
  have μU : P.mean (fun xs=>|U xs/S-1|)≤1/64 := by
    let F := fun z : Option (Fin (n+2)→ℤ)=>|PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o.ask z/S-1|
    change P.mean (fun xs=>F (completed xs))≤_
    rw [PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=a) N jp f s rootp F]
    have uu : AuxiliaryCompletedLaw.expectation (Q:=Q) (r:=a) N f s
        (fun xs=>|PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o.ask xs/
          (∑v∈J,actualDensity q Q a o.ask v)-1|)≤3*(error N)^1 := by
      simp only [PhysicalLateAuxiliaryProxyFluctuation.observable,if_neg branch,←show J=
        points (j:=j) (r:=r) (N:=N) q p Q a s from rfl]
      simpa only [pow_one] using! u
    have y : AuxiliaryCompletedLaw.expectation (Q:=Q) (r:=a) N f s F≤3*(error N)^1 := by
      simpa only [F,mS] using uu
    exact y.trans (by simpa only [pow_one] using proxyPrice.2.1)
  have pU : P.prob (fun xs=>S/64< |U xs-S|)≤3*(D N)^(-7*B N) := by
    let F := fun z : Option (Fin (n+2)→ℤ)=>PhysicalLateAuxiliaryProxyTail.fail S
      (PhysicalLateAuxiliaryProxyFluctuation.observable p Q a s f o.ask z)
    change P.mean (fun xs=>F (completed xs))≤_
    rw [PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=a) N jp f s rootp F]
    exact tail n q p Q a deg pp kind req hQ ha b base s phase o
  have cut := FiniteRealizedTail.centered P Z U T Sp ZUT μU
  have sT (xs : List (Option ℤ)) : (T xs/S)^2≤(8*capFactor)^2*(T xs/d)^2 := by
    have a := div_le_div_of_nonneg_left (abs_nonneg (T xs)) (div_pos dp (mul_pos (by norm_num) hp)) S_L
    have k : |T xs|/(d/(8*capFactor))=8*capFactor*(|T xs|/d) := by rw [div_div_eq_mul_div,←mul_div_assoc,mul_comm]
    rw [k] at a
    have t := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) Sp.le) a 2
    have eS : (|T xs|/S)^2=(T xs/S)^2 := by rw [div_pow,div_pow,sq_abs]
    have eD : (|T xs|/d)^2=(T xs/d)^2 := by rw [div_pow,div_pow,sq_abs]
    rw [eS,mul_pow,eD] at t
    exact t
  have s := P.mono (fun xs _=>sT xs)
  rw [P.mean_scale] at s
  apply cut.trans (add_le_add pU _)
  unfold residualPrice
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left s (by norm_num)

end LateAuxiliaryTailAtFibre
#print axioms LateAuxiliaryTailAtFibre.original
