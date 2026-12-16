module

public import PhysicalEarlyScalarSpan

@[expose] public section

/-! Astra 6.2. Exact denominator-weighted deterministic normalisation on the first three own-source windows. -/
noncomputable section
namespace PhysicalEarlyPrintedReference
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainRoutedSchedule
open FifthOwnRationalPopulation
open AuxiliaryOuterReferences (Site)
open scoped Topology Classical BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

def atDenominator (N : ℕ) (j : Fin 5) (b : ℕ) : ℝ :=
  FixedContentBand.dens (levelBits N (route j+1))
    ⌊ShortScorePhysicalWidth.outer N 1 (fieldHeight N*sourceWidth N j) b 0⌋₊ 1

def normalizer (N : ℕ) (j : Fin 5) (p : ℕ) : ℝ :=
  let M:=fieldHeight N
  let V:=sourceWidth N j
  ((nums (rationalCutoff N) M V p).card:ℝ)*(∑b∈dens V,atDenominator N j b)/(M:ℝ)

private theorem aggregate (n m d x c k : ℝ)
    (l : n/m*(d*(c/k))≤n/m*x) (u : n/m*x≤n/m*(d*(k*c))) :
    n*d/m*c/k≤n*x/m ∧ n*x/m≤k*(n*d/m*c):=by
  simp only [div_eq_mul_inv] at *
  ring_nf at *
  exact ⟨l,u⟩

theorem band (rh : RiemannHypothesis) (k : ℝ) (kp : 1<k) : ∀ᶠ N : ℕ in atTop,
    ∀(j : Fin 5) (p : ℕ),j.val<3 →
    let M:=fieldHeight N
    let V:=sourceWidth N j
    let c:=MainRoutedEarlyNormalization.density N j 1
    let v:=reference (rationalCutoff N) M V p*c
    v/k≤normalizer N j p ∧ normalizer N j p≤k*v := by
  have kp0:=zero_lt_one.trans kp
  filter_upwards [PhysicalEarlyScalarSpan.sites rh (log k) (log_pos kp),PhysicalEarlyScalarSpan.cut,
    MainRoutedMarked.nonzeroRoute,FifthOwnSeparated.coefficientPrices,fieldAndWidthTop.1.eventually_gt_atTop 0]
    with N transfer high ranges coeff mp
  intro j p early M V c v
  let e:=levelBits N (route j)
  have vp : 0<V:=Nat.pow_pos (by decide)
  have q1 : 1≤(2:ℕ)^e:=Nat.pow_pos (by decide)
  obtain ⟨elo,ehi,enext,_⟩:=ranges j early
  let site (b : ℕ) (lo : (V:ℝ)/2≤b) (hi : b≤V) : Site M V :=
    ⟨M*V,b,0,Nat.mul_pos mp vp,by push_cast;exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num),
      le_rfl,lo,hi,le_rfl,zero_le_one⟩
  let a:=site V (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
  have point (b : ℕ) (hb : b∈dens V) : c/k≤atDenominator N j b ∧ atDenominator N j b≤k*c:=by
    have natlo : V≤2*b:=by have h:=(denominatorData hb).2.1;omega
    have lo : (V:ℝ)/2≤b:=by exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast (by omega : V≤b*2))
    let t:=site b lo (denominatorLe hb)
    have both (x y : Site M V):=transfer e 1 (61/50) x y 1 1 elo ehi (by norm_num) (by norm_num)
      enext Nat.one_pos q1 coeff.2.2.1 Nat.one_pos q1 Nat.one_pos q1 (by decide) (by decide) (high j)
    have l:=both t a
    have u:=both a t
    rw [exp_log kp0] at l u
    change c≤k*atDenominator N j b at l
    change atDenominator N j b≤k*c at u
    exact ⟨(div_le_iff₀ kp0).mpr (l.trans_eq (mul_comm _ _)),u⟩
  have low:=sum_le_sum (s:=dens V) (fun b hb=>(point b hb).1)
  have up:=sum_le_sum (s:=dens V) (fun b hb=>(point b hb).2)
  simp only [sum_const,nsmul_eq_mul] at low up
  let n:ℝ:=(nums (rationalCutoff N) M V p).card
  let d:ℝ:=(dens V).card
  let factor:=n/(M:ℝ)
  have fn : 0≤factor:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have l:=mul_le_mul_of_nonneg_left low fn
  have u:=mul_le_mul_of_nonneg_left up fn
  change factor*(d*(c/k))≤factor*(∑b∈dens V,atDenominator N j b) at l
  change factor*(∑b∈dens V,atDenominator N j b)≤factor*(d*(k*c)) at u
  change n*d/(M:ℝ)*c/k≤n*(∑b∈dens V,atDenominator N j b)/(M:ℝ) ∧
    n*(∑b∈dens V,atDenominator N j b)/(M:ℝ)≤k*(n*d/(M:ℝ)*c)
  exact aggregate n (M:ℝ) d _ c k l u

end PhysicalEarlyPrintedReference
#print axioms PhysicalEarlyPrintedReference.band
