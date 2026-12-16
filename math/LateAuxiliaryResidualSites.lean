module

public import LateAuxiliaryNearTape
public import LateAuxiliaryPositiveScalar
public import PhysicalLateAuxiliaryProxyPrice

@[expose] public section

/-! Astra 6.2. Actual uncentered and centered all-angle prices for late
auxiliary boxes, including the diagonal of a singleton rational fibre. -/
noncomputable section
namespace LateAuxiliaryResidualSites
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open FifthSourcePairCase (fixed)
open FifthChildPointCase (value)
open FifthChildPairAtSearch (strip)
open FifthWindowCase (baseForm)
open PhysicalPointTest AuxiliaryPrintedScales
open OriginalMainCalibration (Mode)
open scoped Topology Classical
set_option maxHeartbeats 9600000
set_option maxRecDepth 22000

def price (N : ℕ) : ℝ := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1

def diagCost (N : ℕ) : ℝ := 4*price N+1+(D N)^(18000:ℝ)

def pairCost (N : ℕ) : ℝ := (8*((price N)^2+2)+1)+((D N)^(18000:ℝ))^2

def observable {j : ℕ} {r : Row} {N n q Q a : ℕ} (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (v : ℕ×ℕ) (z : Fin (n+2)→ℤ) : ℝ :=
  let X := AuxiliaryPointDensity.radius (du j) N q Q a v
  let h := (FifthSourceUnit.step Q a v).natAbs
  PhysicalLateAuxiliarySignedPair.residual j N h o X (value q Q a f v z)

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q a : ℕ) (c b : ℕ→ℤ),
      n+2=fieldDegree j N → 0<p → N.Coprime p →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      Q∈fieldPrimes M → a∈offsets M → (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
      FifthBaseCenter.homogeneous c (fieldDegree j N) (a:ℤ) (Q:ℤ)=N →
      (∀i : ℕ,0< i → i≤fieldDegree j N → |(c i:ℝ)|≤(Q:ℝ)/2) →
      (∀i,0≤b i ∧ b i≤1) →
      let f := fixed n Q a c b
      FieldIncidences.evaluation f (a,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 → ∀s : ZMod q,(q=1 ∨ admissible q Q a s) →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let P := AuxiliaryTaggedPoints.points q p y M V Q a s
      let d := actualDensity q Q a o.ask
      let T := observable (q:=q) (Q:=Q) (a:=a) f o.ask
      let E := AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s
      (∀v∈P,E (fun z=>T v z*T v z)≤diagCost N*d v) ∧
      (∀v∈P,∀w∈P,v≠w→E (fun z=>T v z*T w z)≤pairCost N*d v*d w) := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryNearTape.original rh grh late row ω ω0,
    LateAuxiliaryPositiveScalar.actual rh grh late row ω ω0,
    PhysicalLateAuxiliaryProxyCap.point rh late row ω ω0,PhysicalLateAuxiliaryProxyPrice.polynomial,
    PhysicalLateAuxiliaryScaleBounds.actual late row,requestCaps late row,LateAuxiliaryRootLaw.finite late,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1,geometry] with N near scalar proxy polynomial scales caps law low big geo
  intro n q p Q a c b deg pp tag kind req M V y hQ ha rough anchor digits bits f fa bin mon bd s ad o P d T E
  have qp : 0<q := kind.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,low.trans_le z.2⟩)
  have masses := law n q Q a deg qY qKind f s ad (fun _=>0) (by simp)
  have mp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le masses.1
  have j0 : 0<N.size := big
  let K := (D N)^(18000:ℝ)
  let I := fun (v : ℕ×ℕ) z=>(test o.ask).read (value q Q a f v z)
  let U := fun (v : ℕ×ℕ) z=>I v z-T v z
  have K0 : 0≤K := rpow_nonneg (zero_le_one.trans geo.1) _
  have pd (v : ℕ×ℕ) : 0≤d v := refNonneg _ _ _
  have iu (v : ℕ×ℕ) (z : Fin (n+2)→ℤ) : 0≤I v z ∧ I v z≤1 := (test o.ask).unit _
  have C (v : ℕ×ℕ) (vm : v∈P) (z : Fin (n+2)→ℤ) :
      0≤U v z ∧ U v z≤1 ∧ U v z≤K*d v := by
    have vv : PointData q (max y p) M V Q a s v := by
      with_reducible exact pointData s hQ ha (AuxiliaryTaggedPoints.physicalWithTag s pp hQ ha vm)
    let h := (FifthSourceUnit.step Q a v).natAbs
    let t := (v.1:ℝ)/v.2
    have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
    have hL := AuxiliaryOriginalPair.stepLower vv
    have hV := stepBound vv
    have ⟨bL,t0,t1⟩ := strip vv
    have tU := t1.trans (by norm_num : (11/12:ℝ)≤1)
    have u := proxy q h v.2 t o qp qY hp hL hV bL (denominatorLe vv.denominator) t0 tU
      (value q Q a f v z)
    have u1 : 0≤U v z ∧ U v z≤1 ∧ U v z≤2*(h.size:ℝ)*exp (4+32*257*L N)*d v := u.2
    exact ⟨u1.1,u1.2.1,u1.2.2.trans (mul_le_mul_of_nonneg_right
      (polynomial h (hV.trans scales.2.2.2.2.2.2.2)) (pd v))⟩
  have bound (v : ℕ×ℕ) (vm : v∈P) : E (I v)≤(4*price N+1)*d v :=
    (scalar n q p Q a c b deg pp tag kind req hQ ha rough anchor digits bits fa bin mon bd s ad v vm o).2
  have Eq (v : ℕ×ℕ) (z : Fin (n+2)→ℤ) : T v z=I v z-U v z := by dsimp only [U];ring
  refine ⟨?_,?_⟩
  · intro v vm
    have zz (z : Fin (n+2)→ℤ) : T v z*T v z≤I v z+K*d v := by
      have test := iu v z
      have prox := C v vm z
      have I2 := mul_le_of_le_one_right test.1 test.2
      have U2 := mul_le_of_le_one_right prox.1 prox.2.1
      rw [Eq v z]
      nlinarith only [I2,U2,prox.2.2,mul_nonneg test.1 prox.1]
    have x := AuxiliarySquareExpansion.addBound (Q:=Q) (r:=a) j0 f s mp (mul_nonneg K0 (pd v)) zz
    exact x.trans ((add_le_add_left (bound v vm) _).trans_eq (by dsimp only [diagCost,K];ring))
  · intro v vm w wm ne
    have zz (z : Fin (n+2)→ℤ) : T v z*T w z≤I v z*I w z+K^2*d v*d w := by
      have vU := C v vm z
      have wU := C w wm z
      have m := mul_le_mul vU.2.2 wU.2.2 wU.1 (mul_nonneg K0 (pd v))
      rw [Eq v z,Eq w z]
      nlinarith only [m,mul_nonneg (iu v z).1 wU.1,mul_nonneg (iu w z).1 vU.1]
    have k0 : 0≤K^2*d v*d w := mul_nonneg (mul_nonneg (sq_nonneg _) (pd v)) (pd w)
    have x := AuxiliarySquareExpansion.addBound (Q:=Q) (r:=a) j0 f s mp k0 zz
    have t := near n q p Q a c b deg pp tag kind req hQ ha rough anchor digits bits fa bin mon bd s ad v vm w wm ne o o
    have t' : E (fun z=>I v z*I w z)≤(8*((price N)^2+2)+1)*d v*d w :=
      (le_abs_self _).trans t.2.2.2.2.1
    exact x.trans ((add_le_add_left t' _).trans_eq (by dsimp only [pairCost,K];ring))

end LateAuxiliaryResidualSites
#print axioms LateAuxiliaryResidualSites.actual
