module

public import AuxiliaryCleanTape

@[expose] public section

/-! Astra 6.2. Numerical and finite schedule facts needed to turn
one-row auxiliary debits into a fixed-depth source bound. -/
noncomputable section
namespace AuxiliaryScheduleBounds
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryCleanTape AuxiliaryChildDebit
open AuxiliaryIncomingReferenceBudget
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

def intervalPrimes (u v : ℕ) := (Ioc u v).filter Nat.Prime

theorem splitPrimes {u v w : ℕ} (uv : u≤v) (vw : v≤w) :
    intervalPrimes u w=intervalPrimes u v∪intervalPrimes v w := by
  ext p
  by_cases h : p.Prime
  · simp only [intervalPrimes,mem_union,mem_filter,mem_Ioc,h,and_true]
    omega
  · simp only [intervalPrimes,mem_union,mem_filter,mem_Ioc,h,and_false,or_false]

theorem disjointPrimes {u v w : ℕ} : Disjoint (intervalPrimes u v) (intervalPrimes v w) := by
  apply disjoint_left.mpr
  intro p hp hq
  have l := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have r := (mem_Ioc.mp (mem_filter.mp hq).1).1
  omega

theorem octaveSum {u v : ℕ} (uv : u≤v) (g : ℕ→ℝ) :
    (∑k∈Ico u v,∑l∈band k,g l)=∑l∈intervalPrimes (2^u) (2^v),g l := by
  induction v with
  | zero =>
    have eq : u=0 := by omega
    subst u
    simp [intervalPrimes]
  | succ v ih =>
    by_cases h : u=v+1
    · subst u;simp [intervalPrimes]
    have lo : u≤v := by omega
    have ins : Ico u (v+1)=insert v (Ico u v) := by
      ext k
      simp only [mem_Ico,mem_insert]
      omega
    have notMem : v∉Ico u v := by simp
    rw [ins,sum_insert notMem,ih lo,splitPrimes (Nat.pow_le_pow_right (by decide) lo)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ v)),sum_union disjointPrimes]
    rw [add_comm]
    congr 1
    simp only [band,CompleteBandMoment.band,PrimeCharacteristic.primes,intervalPrimes,pow_succ,mul_comm]

theorem harmonicChild {R : Row} (N : ℕ) :
    (∑q : Child R N,(1:ℝ)/(q.val:ℝ))≤1+log (childCap R N:ℝ) := by
  have sub : children R N⊆Icc 1 (childCap R N) := by
    intro q h
    exact mem_Icc.mpr ⟨(mem_filter.mp h).2.pos,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  rw [show (univ : Finset (Child R N))=(children R N).attach from Finset.univ_eq_attach _]
  have b := (sum_attach (children R N) (fun q : ℕ=>(1:ℝ)/(q:ℝ))).trans_le
    (sum_le_sum_of_subset_of_nonneg sub (fun q _ _=>one_div_nonneg.mpr (Nat.cast_nonneg q)))
  have e := harmonic_le_one_add_log (childCap R N)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at e
  simp only [Rat.cast_inv,Rat.cast_natCast] at e
  exact b.trans (by simpa only [one_div] using e)

theorem reciprocalSchwarz {R : Row} {N : ℕ} (x : Child R N→ℝ) (h : ∀q,0≤x q) :
    (∑q : Child R N,sqrt (x q)/(q.val:ℝ))≤
      sqrt (∑q : Child R N,(1:ℝ)/(q.val:ℝ))*sqrt (∑q : Child R N,x q/(q.val:ℝ)) := by
  let f := fun q : Child R N => (1:ℝ)/(q.val:ℝ)
  let g := fun q : Child R N => x q/(q.val:ℝ)
  have f0 (q) : 0≤f q := one_div_nonneg.mpr (Nat.cast_nonneg _)
  have g0 (q) : 0≤g q := div_nonneg (h q) (Nat.cast_nonneg _)
  have b := Real.sum_sqrt_mul_sqrt_le univ f0 g0
  apply le_trans _ b
  apply sum_le_sum
  intro q _
  have qp : 0<(q.val:ℝ) := Nat.cast_pos.mpr (Fact.out : q.val.Prime).pos
  rw [←sqrt_mul (f0 q)]
  dsimp only [f,g]
  rw [div_mul_div_comm,one_mul,←pow_two,sqrt_div (h q),sqrt_sq qp.le]

theorem scaleCaps {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,
      ((active R N).card:ℝ)≤(D N)^3 ∧ 1+log (childCap R N:ℝ)≤(D N)^3 := by
  filter_upwards [AuxiliaryPointDensity.cap mainD 2048 constants.2.2.1 (by norm_num),
    scales row,rowCuts row,geometry,Dtop.eventually_ge_atTop 5000] with N cap scales cuts geo Dlarge
  have dp := zero_lt_one.trans_le geo.1
  have a : (D N)^(1/3:ℝ)≤D N := (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ)≤1)).trans_eq (rpow_one _)
  have Hcap : H N≤(D N)^2 := by
    unfold H
    rw [pow_two]
    exact mul_le_mul a geo.2.2.2.2 (zero_le_one.trans geo.2.1) dp.le
  have zp (j : ℕ) : 0<(2:ℕ)^j := Nat.pow_pos (by decide)
  have ca := scales.2.2.2.2.1
  have tail := cap (childCap R N) (zp _) (cuts.2.trans ca)
  have head := cap (parentCap R N) (zp _) ca
  have mult := mul_le_mul_of_nonneg_right Dlarge (sq_nonneg (D N))
  have lg : (1/2:ℝ)≤log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  have copy : (parentExp R N:ℝ)≤4098*H N := by
    change log ((2^parentExp R N:ℕ):ℝ)≤_ at head
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at head
    have h := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (parentExp R N))
    linarith only [h,head]
  have sz : ((active R N).card:ℝ)≤parentExp R N := by
    apply Nat.cast_le.mpr
    simp only [active,Nat.card_Ico]
    exact Nat.sub_le _ _
  constructor
  · exact sz.trans (copy.trans (by nlinarith only [Hcap,mult,sq_nonneg (D N)]))
  · have d2 : (1:ℝ)≤(D N)^2 := one_le_pow₀ (n := _) geo.1
    nlinarith only [tail,Hcap,mult,d2]

/-- Iterating the square-root debit a fixed number of times. -/
theorem iteration {δ K : ℝ} (δ0 : 0<δ) (δ1 : δ≤1) (K1 : 1≤K) (x : ℕ→ℝ)
    (initial : x 0=0) (step : ∀j,x (j+1)≤K*(δ+sqrt (x j))) :
    ∀k : ℕ,x (k+1)≤4*K^2*δ^(1/(2:ℝ)^k) := by
  have K0 : 0≤K := zero_le_one.trans K1
  intro k
  induction k with
  | zero =>
    have first := step 0
    rw [initial,sqrt_zero,add_zero] at first
    simp only [pow_zero,div_one,rpow_one]
    exact first.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left K1 K0]) δ0.le)
  | succ k ih =>
    let α := 1/(2:ℝ)^k
    let β := 1/(2:ℝ)^(k+1)
    have βeq : β=α*(1/2:ℝ) := by dsimp only [β,α];rw [pow_succ];ring
    have β1 : β≤1 := (div_le_one (pow_pos (by norm_num) _)).mpr (one_le_pow₀ (n := _) (by norm_num))
    have pr : δ≤δ^β := (rpow_one δ).symm.le.trans (rpow_le_rpow_of_exponent_ge δ0 δ1 β1)
    have sq : sqrt (4*K^2*δ^α)=2*K*δ^β := by
      rw [sqrt_mul (mul_nonneg (by norm_num) (sq_nonneg _)),sqrt_mul (by norm_num : (0:ℝ)≤4),
        sqrt_sq K0,show sqrt (4:ℝ)=2 by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ)≤2)],Real.sqrt_eq_rpow,←rpow_mul δ0.le,βeq]
    have su := (sqrt_le_sqrt ih).trans_eq sq
    have run := step (k+1)
    have dir : K*(δ+sqrt (x (k+1)))≤K*(δ^β+2*K*δ^β) :=
      mul_le_mul_of_nonneg_left (add_le_add pr su) K0
    apply run.trans (dir.trans ?_)
    have factor : K*(1+2*K)≤4*K^2 := by nlinarith only [mul_le_mul_of_nonneg_left K1 K0]
    exact (by rw [←one_add_mul,←mul_assoc]; exact mul_le_mul_of_nonneg_right factor (rpow_nonneg δ0.le _))

end AuxiliaryScheduleBounds
#print axioms AuxiliaryScheduleBounds.octaveSum
#print axioms AuxiliaryScheduleBounds.iteration
