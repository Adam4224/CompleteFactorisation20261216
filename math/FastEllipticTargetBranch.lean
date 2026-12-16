module

public import FastEllipticTargetOnly
import all FastEllipticPublished
import all FastEllipticSchedule

@[expose] public section

/-! Astra 6.2. The exact printed elliptic trial count pays the
logarithms from the target and secondary populations. -/
noncomputable section
namespace FastEllipticTargetBranch
open Real Finset Filter FastEllipticTargetOnly FastEllipticSchedule FastEllipticPublished
open GuardedEllipticTrial GuardedEllipticProbability FastEllipticBranch
open private targetCard from FastEllipticPublished
open private logFour logLeBits timeMono trialPower confidenceEventually from FastEllipticSchedule
open scoped Classical Topology
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000

def rate (c : ℝ) (p q y : ℕ) : ℝ :=
  (c^2/16)*exp (-((beta+slack)*time p))/(log (y:ℝ)*log (q:ℝ))

theorem goodSplitProbability {a p q : ℕ} [NeZero a] [NeZero p] [NeZero q]
    [Fact p.Prime] [Fact q.Prime] {ct : ℝ} (ct0 : 0<ct) (source : TargetTriples ct)
    (divides : p*q∣a) (cop : p.Coprime q) (p3 : 3<p) (q3 : 3<q)
    (primeTest : ℕ→Bool) (correct : ∀r,primeTest r=decide r.Prime) (y w s : ℕ)
    (py : p≤y) (cut : NumericalPrimeBands.cutoff p≤w) (good : ¬NumericalPrimeBands.bad p)
    (enough : 6≤expectedOrders p) :
    rate (constant ct) p q y≤splitProbability a primeTest y w (s+1) := by
  let c := constant ct
  have c0 : 0<c := constant_pos ct0
  let G := Nat.card {t : Draw (ZMod p) // TargetGood y w t}
  let L := ⌈c*(q:ℝ)^3/log (q:ℝ)⌉₊
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast (show 1<p by omega))
  have lq : 0<log (q:ℝ) := log_pos (by exact_mod_cast (show 1<q by omega))
  have ly : log (p:ℝ)≤log (y:ℝ) := log_le_log pp (by exact_mod_cast py)
  let S := centredOrders p
  have lG := source p p3 S (fun _ ht => (mem_filter.mp ht).2)
  have sub := goodOrderCount good enough
  have capR : (Nat.card (ModelOrders p S):ℝ)≤(G:ℝ) := by
    exact_mod_cast targetCard py cut
  have main : (c/2)*(p:ℝ)^3*exp (-((beta+slack)*time p))/log (p:ℝ)≤(G:ℝ) := by
    refine le_trans ?_ (lG.trans capR)
    have s1 := mul_le_mul (constant_le ct0) sub (by positivity : 0≤expectedOrders p/2) ct0.le
    have s2 := mul_le_mul_of_nonneg_right s1 (by positivity : 0≤(p:ℝ)^2)
    have s3 := mul_le_mul_of_nonneg_right s2 (sqrt_nonneg (p:ℝ))
    refine (div_le_div_of_nonneg_right s3 lp.le).trans_eq' ?_
    apply congrArg (fun n : ℝ => n / log (p:ℝ))
    change c * (sqrt (p:ℝ) * exp (-((beta+slack)*time p)) / 2) * (p:ℝ)^2 *
      sqrt (p:ℝ) = (c/2)*(p:ℝ)^3*exp (-((beta+slack)*time p))
    calc
      _ = c*(sqrt (p:ℝ)*sqrt (p:ℝ))*exp (-((beta+slack)*time p))*(p:ℝ)^2/2 := by ring
      _ = _ := by
        rw [mul_self_sqrt pp.le]
        ring
  have second (r : ℕ) (prime : r.Prime) : L≤Nat.card {t : Draw (ZMod q) // SecondGood r t} :=
    Nat.ceil_le.mpr (secondary ct0 source q q3 r prime)
  have lowerL : c*(q:ℝ)^3/log (q:ℝ)≤(L:ℝ) := Nat.le_ceil _
  have lowerL0 : 0≤c*(q:ℝ)^3/log (q:ℝ) :=
    div_nonneg (mul_nonneg c0.le (pow_nonneg qp.le 3)) lq.le
  have bound := splitProbabilityFromCounts divides cop primeTest correct y w G L s le_rfl second
  calc
    rate c p q y ≤ c^2/16*exp (-((beta+slack)*time p))/(log (p:ℝ)*log (q:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos lp lq)
        (mul_le_mul_of_nonneg_right ly lq.le)
    _ = ((c/2)*(p:ℝ)^3*exp (-((beta+slack)*time p))/log (p:ℝ))*(c*(q:ℝ)^3/log (q:ℝ))
        /(8*(p:ℝ)^3*(q:ℝ)^3) := by
      field_simp [lp.ne',lq.ne',pp.ne',qp.ne']
      ring
    _ ≤ ((G:ℝ)*L)/(8*(p:ℝ)^3*(q:ℝ)^3) :=
      div_le_div_of_nonneg_right (mul_le_mul main lowerL lowerL0 (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := bound

theorem logBudget {a q y : ℕ} (q4 : 4≤q) (y4 : 4≤y) (qa : q≤a) :
    log (y:ℝ)*log (q:ℝ)≤((a.size:ℝ)+y.size+1)^2 := by
  have Y := logLeBits (show 0<y by omega)
  have Q := logLeBits (show 0<q by omega)
  have A : log (q:ℝ)≤(a.size:ℝ) := Q.trans (by exact_mod_cast Nat.size_le_size qa)
  have mul := mul_le_mul Y A
    ((logFour q4).trans' (by norm_num : (0:ℝ)≤1)) (Nat.cast_nonneg _)
  apply mul.trans
  let z : ℝ := (a.size:ℝ)+y.size+1
  have A' : (a.size:ℝ)≤z := by dsimp only [z]; linarith only [show 0≤(y.size:ℝ) by positivity]
  have Y' : (y.size:ℝ)≤z := by dsimp only [z]; linarith only [show 0≤(a.size:ℝ) by positivity]
  simpa only [z,pow_two] using mul_le_mul Y' A' (Nat.cast_nonneg _) (by positivity : 0≤z)

theorem paidTrials {c : ℝ} {a p q y L : ℕ} (p4 : 4≤p) (q4 : 4≤q) (py : p≤y) (qa : q≤a)
    (confidence : 128≤c^2/16*exp (2*slack*time y)) :
    128*(L:ℝ)≤(trials a y L:ℝ)*rate c p q y := by
  have y4 := p4.trans py
  have lp : 0<log (y:ℝ)*log (q:ℝ) :=
    mul_pos (zero_lt_one.trans_le (logFour y4)) (zero_lt_one.trans_le (logFour q4))
  have ratio : (1:ℝ)≤((a.size:ℝ)+y.size+1)^2/(log (y:ℝ)*log (q:ℝ)) :=
    (le_div_iff₀ lp).mpr (by simpa using logBudget (a:=a) q4 y4 qa)
  have rp : exp (-((beta+slack)*time y))≤exp (-((beta+slack)*time p)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (timeMono p4 py)
      (by norm_num [beta,slack,NumericalPrimeBands.beta,NumericalPrimeBands.slack])))
  have pp := trialPower y4
  let power : ℕ := 2^(SmallPart.ceilDiv (500021213*bits y) 707100000)
  have confScaled : (128:ℝ)*(L:ℝ)≤c^2/16*exp (2*slack*time y)*L :=
    mul_le_mul_of_nonneg_right confidence (Nat.cast_nonneg L)
  have power0 : 0≤(power:ℝ) := Nat.cast_nonneg power
  have ec0 := (exp_pos (-((beta+slack)*time p))).le
  have ey0 := (exp_pos (-((beta+slack)*time y))).le
  have scale0 : 0≤(L:ℝ)*(c^2/16) :=
    mul_nonneg (Nat.cast_nonneg L) (div_nonneg (sq_nonneg c) (by norm_num))
  have price0 := mul_nonneg scale0 (mul_nonneg power0 ec0)
  calc
    (128:ℝ)*(L:ℝ) ≤ c^2/16*exp (2*slack*time y)*L := confScaled
    _ = (L:ℝ)*(c^2/16)*(exp ((beta+3*slack)*time y)*exp (-((beta+slack)*time y))) := by
      rw [←exp_add,show (beta+3*slack)*time y + -((beta+slack)*time y)=2*slack*time y by ring]
      ring
    _ ≤ (L:ℝ)*(c^2/16)*((power:ℝ)*exp (-((beta+slack)*time p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul pp rp ey0 power0) scale0
    _ ≤ (L:ℝ)*(c^2/16)*((power:ℝ)*exp (-((beta+slack)*time p)))*
        (((a.size:ℝ)+y.size+1)^2/(log (y:ℝ)*log (q:ℝ))) :=
      le_mul_of_one_le_right price0 ratio
    _ = _ := by
      have shape : trials a y L=(a.size+y.size+1)^2*L*power := rfl
      rw [shape,rate]
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      ring

theorem cleanBranchFailure {ct : ℝ} (ct0 : 0<ct) (source : TargetTriples ct) :
    ∃P Y : ℕ,∀(a p q y B L : ℕ) [NeZero a] [NeZero p] [NeZero q]
      [Fact p.Prime] [Fact q.Prime], P≤p → Y≤y → 3<p → 3<q → 0<B → p≤y →
      p*q∣a → p.Coprime q → ¬NumericalPrimeBands.bad p →
      ∀(primeTest : ℕ→Bool), (∀r,primeTest r=decide r.Prime) →
      failureProbability a primeTest y (width y) (B^4) (trials a y L)≤exp (-128*(L:ℝ)) := by
  obtain ⟨P,orders⟩ := eventually_atTop.mp enoughEventually
  obtain ⟨Y,confidence⟩ := eventually_atTop.mp (confidenceEventually (constant_pos ct0))
  refine ⟨P,Y,?_⟩
  intro a p q y B L _ _ _ _ _ hp hy p3 q3 B0 py div cop good primeTest correct
  have p4 : 4≤p := by omega
  have q4 : 4≤q := by omega
  have qa := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne a)) ((dvd_mul_left q p).trans div)
  let s := B^4-1
  have bitCap : s+1=B^4 := Nat.sub_add_cancel (Nat.one_le_pow _ _ B0)
  have lower := goodSplitProbability ct0 source div cop p3 q3 primeTest correct y (width y) s py
    (widthCovers p4 py) good (orders p hp)
  rw [bitCap] at lower
  have r0 : 0≤rate (constant ct) p q y := by
    unfold rate
    have y0 := (logFour (p4.trans py)).trans' (by norm_num : (0:ℝ)≤1)
    have q0 := (logFour q4).trans' (by norm_num : (0:ℝ)≤1)
    exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (exp_pos _).le)
      (mul_nonneg y0 q0)
  have pay := paidTrials p4 q4 py qa (confidence y hy) (L:=L)
  exact (amplified primeTest y (width y) (B^4) (trials a y L) r0 lower).trans
    (exp_le_exp.mpr (by simpa only [neg_mul] using (neg_le_neg pay)))

end FastEllipticTargetBranch
#print axioms FastEllipticTargetBranch.paidTrials
#print axioms FastEllipticTargetBranch.cleanBranchFailure
