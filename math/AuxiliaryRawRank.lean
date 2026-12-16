module

public import AuxiliaryPrintedFieldSupply
public import AuxiliaryStoppedQuota

@[expose] public section

/-! Astra 6.2. Inclusion in the literal auxiliary raw rank domain,
and the strict printed room for the relative clean-candidate rates. -/
noncomputable section
namespace AuxiliaryRawRank
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open FifthChildRationalPopulation (rawBox determinantCard rankSpace rankSpaceBounds)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000

theorem sourceSubset {p y M V Q r : ℕ} [Fact p.Prime] (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (pc : p<Q) :
    AuxiliaryTaggedPoints.points 1 p y M V Q r 0⊆rawBox p M V Q r ((r:ZMod p)*(Q:ZMod p)⁻¹) := by
  intro v hv
  have pp : p.Prime := Fact.out
  have pQ : Q.Coprime p := (Nat.coprime_primes (fieldPrimeData hQ).1 pp).mpr pc.ne'
  have nz : (Q:ZMod p)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr pQ).ne_zero
  obtain ⟨ab,_,eqn,_⟩ := mem_filter.mp hv
  have den := (mem_erase.mp (mem_product.mp ab).2)
  have cb := (mem_erase.mp den.2).2
  let k := PhysicalRationalHistogram.numerator Q r p v
  have eq : Q*v.1+p*k=r*v.2 := eqn
  have congr := congrArg (fun j : ℕ=>(j:ZMod p)) eq
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at congr
  have z : (v.1:ZMod p)=((r:ZMod p)*(Q:ZMod p)⁻¹)*(v.2:ZMod p) := by
    calc
      _ = (Q:ZMod p)⁻¹*((Q:ZMod p)*(v.1:ZMod p)) := by rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
      _ = _ := by rw [congr];ring
  have nb : ¬p∣v.2 := pp.coprime_iff_not_dvd.mp (((Nat.coprime_primes (denominatorData cb).1 pp).mpr den.1).symm)
  have ph := AuxiliaryTaggedPoints.physical 0 pp.pos hQ hr hv
  obtain ⟨ds,lit,l,u,_,_,_⟩ := mem_filter.mp ph
  obtain ⟨aa,_⟩ := mem_product.mp ds
  exact mem_filter.mpr ⟨mem_product.mpr ⟨aa,(mem_filter.mp cb).1⟩,lit,l,u,z,nb⟩

theorem internalSubset {q y M V Q r : ℕ} [Fact q.Prime] (s : ZMod q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) :
    AuxiliaryTaggedPoints.points q 1 y M V Q r s⊆rawBox q M V Q r s := by
  intro v hv
  obtain ⟨ab,_,_,_⟩ := mem_filter.mp hv
  obtain ⟨cb,cp⟩ := AuxiliaryTaggedEnergy.eraseCoprime (Or.inr (Fact.out : q.Prime)) (mem_product.mp ab).2
  have nb : ¬q∣v.2 := (Fact.out : q.Prime).coprime_iff_not_dvd.mp cp.symm
  obtain ⟨ds,lit,l,u,_,_,z⟩ := mem_filter.mp (AuxiliaryTaggedPoints.physical s (by decide) hQ hr hv)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp ds).1,(mem_filter.mp cb).1⟩,lit,l,u,z,nb⟩

theorem rankBound {q M V Q r : ℕ} (qp : 0<q) (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈rawBox q M V Q r s) (primitive : v.1.Coprime v.2) :
    rankSpace (rawBox q M V Q r s).card≤4*(V^2/q)+2 := by
  have b := determinantCard qp s (rawBox q M V Q r s) (by
    intro w hw
    obtain ⟨bw,_,_,_,z,_⟩ := mem_filter.mp hw
    obtain ⟨a,b⟩ := mem_product.mp bw
    exact ⟨(mem_range.mp a).le,(mem_Ioc.mp b).1,(mem_Ioc.mp b).2.trans (by omega),z⟩) hv primitive
  have rank := (rankSpaceBounds (card_pos.mpr ⟨v,hv⟩)).2
  omega

def rationalLoss : ℝ := 1/d/(3*a)
def algebraicLoss (R : Row) : ℝ := ratio R/3
def quota : ℝ := value OneNorm.Auxiliary.budget

theorem strictPrice {R : Row} (row : R∈table) :
    rationalLoss+algebraicLoss R<quota := by

  let g := OneNorm.Auxiliary.scale
  let b := OneNorm.Auxiliary.base
  let dd := OneNorm.Auxiliary.degreeScale
  let B := OneNorm.Auxiliary.budget
  have checked : table.all (fun r=>decide
      (g*(g^3*r.child+b*(g^3+dd^2*r.width))<B*(3*dd*b*g*r.child)))=true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp checked R row)
  have g0 : (0:ℝ)<g := by norm_num [g,OneNorm.Auxiliary.scale]
  have b0 : (0:ℝ)<b := by norm_num [b,OneNorm.Auxiliary.base]
  have d0 : (0:ℝ)<dd := by norm_num [dd,OneNorm.Auxiliary.degreeScale]
  have t0 : (0:ℝ)<R.child := by
    have z := (realRow row).2.1
    unfold value units at z
    push_cast at z
    exact (div_pos_iff.mp z).resolve_right (fun h => (not_lt_of_ge g0.le) h.2) |>.1
  have rat : rationalLoss+algebraicLoss R=
      ((g:ℝ)^3*R.child+b*((g:ℝ)^3+(dd:ℝ)^2*R.width))/(3*dd*b*g*R.child) := by
    unfold rationalLoss algebraicLoss ratio d a value delta baseLevel units
    push_cast
    change 1/((dd:ℝ)/g)/(3*((b:ℝ)/g))+
      (1/((dd:ℝ)/g)+((dd:ℝ)/g)*((R.width:ℝ)/g))/((R.child:ℝ)/g)/3=_
    field_simp [g0.ne',b0.ne',d0.ne',t0.ne'] <;> ring
  have val : quota=(B:ℝ)/g := by unfold quota value units;push_cast;rfl
  rw [rat,val]
  have den : 0<(3:ℝ)*dd*b*g*R.child := by positivity
  apply (div_lt_div_iff₀ den g0).mpr
  have h' : (g:ℝ)*((g:ℝ)^3*R.child+b*((g:ℝ)^3+(dd:ℝ)^2*R.width))<(B:ℝ)*(3*dd*b*g*R.child) := by exact_mod_cast h
  rwa [mul_comm _ (g:ℝ)]

theorem rationalRelative (rh : RiemannHypothesis) {R : Row} (row : R∈table)
    (ε : ℝ) (ep : 0<ε) (small : rationalLoss+ε/2<a) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    let V := alphabet d (value R.width) N
    (V:ℝ)^2/((p:ℝ)*q)*exp (-(rationalLoss+ε)*H N)≤AuxiliaryTwentyReferences.ref R N q p := by
  let η := ε/2
  have ηp := half_pos ep
  filter_upwards [AuxiliaryTaggedPopulation.numerator rh d (value R.width) mainD a mainD 2048 η
    constants.1 (realRow row).1 constants.2.2.1 constants.2.1 constants.2.2.1 (by norm_num) ηp small,
    (AuxiliaryRationalReference.alphTop d (value R.width) constants.1 (realRow row).1).eventually
      (AuxiliaryTaggedPopulation.den rh),
    (AuxiliaryRationalReference.alphTop d (value R.width) constants.1 (realRow row).1).eventually_gt_atTop 1,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0,requestCaps row,
    AuxiliaryRationalReference.logDenCost d (value R.width) η constants.1 (realRow row).1 ηp] with
    N num den Vp Mp caps logCost
  intro q p qp pp cond req V
  obtain ⟨zp,A⟩ := num q p pp (caps q p qp pp req).2.2 cond
  have b := AuxiliaryRationalReference.finiteVolume (ρ:=exp (-((1/d/(3*a)+η)*H N))) qp pp Mp Vp (exp_pos _).le zp A (den q p)
  have ℓ := (exp_le_exp.mpr logCost)
  rw [exp_log (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr Vp)))] at ℓ
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have ld : 0<log (V:ℝ) := log_pos (Nat.one_lt_cast.mpr Vp)
  have h : 8192*(p:ℝ)*q*log (V:ℝ)≤((p:ℝ)*q)*exp (η*H N) := by
    convert mul_le_mul_of_nonneg_left ℓ (mul_nonneg pr.le qr.le) using 1; ring
  apply le_trans _ ((div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (exp_pos _).le)
    (mul_pos (mul_pos (mul_pos (by norm_num) pr) qr) ld) h).trans b)
  have eq : exp (-(rationalLoss+ε)*H N)=exp (-((1/d/(3*a)+η)*H N))/exp (η*H N) := by
    rw [←exp_sub]
    congr 1
    dsimp only [η,rationalLoss]
    ring
  dsimp only [V]
  rw [eq]
  apply le_of_eq
  ring
end AuxiliaryRawRank
#print axioms AuxiliaryRawRank.sourceSubset
#print axioms AuxiliaryRawRank.rankBound
#print axioms AuxiliaryRawRank.strictPrice
#print axioms AuxiliaryRawRank.rationalRelative
