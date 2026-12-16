module

public import LateAuxiliaryWeightedRationalCore
public import LateAuxiliaryProjectionReference

@[expose] public section

/-! Astra 6.2. Normalize the actual weighted rational large-sieve cost
by the positive reference, without deleting deficient rational fibres. -/
noncomputable section
namespace LateAuxiliaryWeightedSieve
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity
open AuxiliaryPrintedScales AuxiliaryTaggedEnergy AuxiliaryOriginalMoment
open AuxiliaryFieldGeometry AuxiliaryActualBudget
open LateAuxiliaryWeightedRationalCore
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale envLower tops primePrice)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 7400000
set_option maxRecDepth 17500

theorem space (δ δv E : ℝ) (dp : 0<δ) (vp : 0<δv) (ep : 0<E) :
    ∀ᶠ N : ℕ in atTop,(alphabet δv E N)^2≤height δ N ∧ alphabet δv E N≤3*height δ N/4 := by
  filter_upwards [alphabetPower δ δv E (1/2) dp vp ep (by norm_num),
    (AuxiliaryRationalReference.alphTop δv E vp ep).eventually_ge_atTop 2] with N bound two
  rw [←sqrt_eq_rpow] at bound
  have h := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp bound
  have h' : (alphabet δv E N)^2≤height δ N := by exact_mod_cast h
  have z : 2*(alphabet δv E N)≤(alphabet δv E N)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right (alphabet δv E N) two
  exact ⟨h',by omega⟩

theorem overhead (δ E K η : ℝ) (dp : 0<δ) (ep : 0<E) (K0 : 0<K) (slack : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,
      K*(4224*log (height δ N:ℝ)*(tops (height δ N) (alphabet δ E N) p*alphabet δ E N).size)
      ≤exp (η*H N) := by
  let c := 1/δ+1
  have cp : 0<c := by dsimp only [c];positivity
  let C := K*4224*c*(4*c+1)
  have Cp : 0<C := by dsimp only [C];positivity
  have L : Tendsto (fun N=>log (H N)/H N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp timeTop
  have cost : Tendsto (fun N=>log C/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log C)
  have F := cost.add (L.const_mul 4)
  simp only [mul_zero,add_zero] at F
  filter_upwards [space δ δ E dp dp ep,logHeightBound δ dp,
    lamTop.eventually_ge_atTop 1,scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1,
    (heightTop δ dp).eventually_ge_atTop 1,F.eventually (gt_mem_nhds slack)] with N sp h lam x Hn mp lim
  intro p
  let M := height δ N
  let V := alphabet δ E N
  let T := tops M V p*V
  have work : workScale N≤(H N)^2 := by
    change rootScale N*H N≤(H N)^2
    have le : rootScale N≤H N := le_mul_of_one_le_right (zero_le_one.trans x) lam
    simpa only [pow_two] using mul_le_mul_of_nonneg_right le (zero_le_one.trans Hn)
  have mcap : log (M:ℝ)≤c*(H N)^2 := h.2.2.trans (mul_le_mul_of_nonneg_left work cp.le)
  have sz := (Nat.cast_le.mpr (Nat.size_le_size (AuxiliaryActualBudget.room (p:=p) sp.1))
     : (T.size:ℝ)≤(M^2).size).trans (logSize (Nat.pow_pos mp : 0<M^2))
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at sz
  have ts : (T.size:ℝ)≤(4*c+1)*(H N)^2 := by nlinarith only [sz,mcap,one_le_pow₀ (n := 2) Hn]
  have z := mul_le_mul mcap ts (Nat.cast_nonneg _) (mul_nonneg cp.le (sq_nonneg _))
  have g : K*(4224*log (M:ℝ)*(T.size:ℝ))≤C*(H N)^4 := by
    have h := mul_le_mul_of_nonneg_left z (mul_pos K0 (by norm_num : (0:ℝ)<4224)).le
    dsimp only [C]
    nlinarith only [h]
  apply g.trans
  apply (log_le_log_iff (mul_pos Cp (pow_pos (zero_lt_one.trans_le Hn) 4)) (exp_pos _)).mp
  rw [log_mul Cp.ne' (pow_ne_zero _ (zero_lt_one.trans_le Hn).ne'),log_pow,log_exp]
  change log C/H N+4*(log (H N)/H N)<η at lim
  have eq : (log C+4*log (H N))/H N=log C/H N+4*(log (H N)/H N) := by ring
  rw [←eq] at lim
  exact ((div_lt_iff₀ (zero_lt_one.trans_le Hn)).mp lim).le

theorem finite (rh : RiemannHypothesis) {q p y M V : ℕ} [NeZero q]
    (m32 : 32≤M) (Mprice : primePrice M≤(M:ℝ)/32) (vol : V^2≤M)
    (pp : 0<p) (qp : q=1 ∨ q.Prime) (pc : p.Coprime q) (short : max (max p q) (max y V)≤3*M/4)
    (w : ℕ→ℝ) (K : ℝ) (K0 : 0≤K) (w0 : ∀b∈AuxiliaryTaggedPopulation.keptDen V q p,0≤w b)
    (compar : ∀b∈AuxiliaryTaggedPopulation.keptDen V q p,∀c∈AuxiliaryTaggedPopulation.keptDen V q p,w b≤K*w c)
    (mpos : 0<AuxiliaryTaggedPopulation.reference q p y M V) :
    let U := tagNumerators q y M V p
    let J := AuxiliaryTaggedPopulation.keptDen V q p
    let m := AuxiliaryTaggedPopulation.reference q p y M V
    let mStar := (U.card:ℝ)*(∑b∈J,w b)/((q.totient:ℝ)*(M:ℝ))
    avg q M (fun Q t=>(weightedCount q p y M V Q w t-projected q p y M V Q w t)^2) ≤
      (K^2*(4224*log (M:ℝ)*(tops M V p*V).size)/m)*mStar^2 := by
  intro U J m mStar
  let T := tops M V p*V
  let c := (∑b∈J,w b)/(J.card:ℝ)
  let C := K*c
  let L := (4224*log (M:ℝ)*T.size)
  let f := fun Q t=>(weightedCount q p y M V Q w t-projected q p y M V Q w t)^2
  have q0 := NeZero.pos q
  have M0 := (by decide : 0<32).trans_le m32
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr q0
  have ML : 1<(M:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le m32)
  have MR := zero_lt_one.trans ML
  have Qt : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr q0)
  have lb := envLower rh m32 Mprice
  have env : 0<envSize M := (div_pos (sq_pos_of_pos MR) (mul_pos (by norm_num) (log_pos ML))).trans_le lb
  have lo : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have Bp : 0<(J.card:ℝ) := by
    by_contra! bad
    have z : (J.card:ℝ)=0 := le_antisymm bad (Nat.cast_nonneg _)
    change 0<(U.card:ℝ)*(J.card:ℝ)/((q:ℝ)*(M:ℝ)) at mpos
    rw [z,mul_zero,zero_div] at mpos
    exact lt_irrefl 0 mpos
  have c0 : 0≤c := div_nonneg (sum_nonneg w0) Bp.le
  have C0 : 0≤C := mul_nonneg K0 c0
  have cap (b : ℕ) (hb : b∈J) : w b≤C := by
    have g := sum_le_sum (s:=J) (fun k hk=>compar b hb k hk)
    simp only [sum_const,nsmul_eq_mul,←mul_sum] at g
    change w b≤K*((∑ k∈J,w k)/(J.card:ℝ))
    rw [←mul_div_assoc]
    exact (le_div_iff₀ Bp).mpr (by simpa only [mul_comm (w b)] using g)
  have paid : (∑b∈J,(w b)^2)≤C^2*(J.card:ℝ) := by
    calc
      _ ≤ ∑ _b∈J,C^2 := sum_le_sum (fun b hb=>pow_le_pow_left₀ (w0 b hb) (cap b hb) 2)
      _ = _ := by simp [mul_comm]
  have price : LateAuxiliaryWeightedRationalCore.price q p y M V w≤
      C^2*AuxiliaryTaggedEnergy.price q p y M V := by
    have h := mul_le_mul_of_nonneg_left paid
      (show 0≤((M:ℝ)^2+4*Real.pi*(T+1))*(T.size:ℝ)*(U.card:ℝ) by positivity)
    dsimp only [LateAuxiliaryWeightedRationalCore.price,AuxiliaryTaggedEnergy.price]
    change ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*((U.card:ℝ)*∑b∈J,(w b)^2))≤_
    nlinarith only [h]
  have raw := integrated q p y M V M0 pp qp pc short w
  have raw' := (le_div_iff₀ lo).mpr ((mul_comm _ _).le.trans raw)
  have n := div_le_div_of_nonneg_right raw' (mul_pos env qR).le
  change avg q M f≤_ at n
  rw [div_div] at n
  have race : avg q M f≤C^2*(L*m) := by
    apply n.trans
    refine (div_le_div_of_nonneg_right price (by positivity)).trans ?_
    rw [mul_div_assoc]
    have d := AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh q0 m32 Mprice vol
    have z : AuxiliaryTaggedEnergy.price q p y M V/(((3*M/4:ℕ):ℝ)*(envSize M*q))≤L*m := by
      dsimp only [L,m,T]
      simpa only [mul_assoc] using d
    exact mul_le_mul_of_nonneg_left z (sq_nonneg _)
  have av : m*c=(U.card:ℝ)*(∑b∈J,w b)/((q:ℝ)*(M:ℝ)) := by
    dsimp only [m,c,AuxiliaryTaggedPopulation.reference,U,J]
    dsimp only [J] at Bp
    field_simp [Bp.ne',qR.ne',MR.ne'] <;> ring
  have mm : m*c≤mStar := by
    rw [av]
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg w0))
      (mul_pos Qt MR) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) MR.le)
  have L0 : 0≤L := mul_nonneg (mul_nonneg (by norm_num) (log_pos ML).le) (Nat.cast_nonneg _)
  have cp : 0≤K^2*L/m := div_nonneg (mul_nonneg (sq_nonneg _) L0) mpos.le
  calc
    _ ≤ C^2*(L*m) := race
    _ = (K^2*L/m)*(m*c)^2 := by dsimp only [C];field_simp [mpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg mpos.le c0) mm 2) cp

end LateAuxiliaryWeightedSieve
#print axioms LateAuxiliaryWeightedSieve.overhead
#print axioms LateAuxiliaryWeightedSieve.finite
