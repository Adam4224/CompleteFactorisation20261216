module

public import FairFiniteRetry
public import CappedIntervalSupport
public import KalaiSamplerCost
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Astra 6.2. A single finite retry quota works simultaneously for every
full or upper-half factored interval with the printed maximum size. -/
noncomputable section
namespace SharedIntervalQuota
open FairStoppedSuffix FairStoppedSuffix.Reader FairFactoredInterval KalaiPhysicalFactored
open FairKalaiRelativeAtoms KalaiProductLaw
open scoped BigOperators

def quality (r : ℕ) : ℝ := (1-(1/2:ℝ)^r)^2
def quota (K r : ℕ) := 4*(r+1)*(K+2)^4
def attempt (lo M U r : ℕ) := trial lo M (blocks U r) (visits U r)

theorem uniform_floor {K M : ℕ} (large : 3≤K) (pos : 0<M) (size : M≤2^(K+1)) :
    (((K:ℝ)+2)^4)⁻¹≤constant M := by
  let A:ℝ:=(K:ℝ)+2
  have ap : 5≤A := by
    have hk : (3:ℝ)≤K := by exact_mod_cast large
    dsimp [A];linarith only [hk]
  have cp:=(constantBounds M).1
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr pos
  have hb : (constant M)⁻¹≤A^4 := by
    by_cases small : M<4
    · have h:=inv_anti₀ (inv_pos.mpr mp) (reciprocal_floor M pos)
      rw [inv_inv] at h
      have u : (M:ℝ)<4 := by exact_mod_cast small
      have v := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) ap 4
      norm_num at v;linarith only [h,u,v]
    · have good:=KalaiAcceptance.trials M (by omega)
      have l0:=Real.log_le_log mp (Nat.cast_le.mpr size)
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at l0
      have two : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have l1 : 1+Real.log (M:ℝ)≤A := by
        have u:=mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (K+1))
        dsimp [A];push_cast at l0 u;linarith only [l0,u]
      have E : Real.exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have E4:=pow_le_pow_left₀ (Real.exp_pos 1).le E 4
      rw [←Real.exp_nat_mul] at E4
      norm_num at E4
      have v:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) ap 3
      norm_num at v
      have upper : Real.exp 4≤A^3 := by linarith only [E4,v]
      have sign : 0≤1+Real.log (M:ℝ) := by
        have m1 : (1:ℝ)≤M := by exact_mod_cast pos
        linarith only [Real.log_nonneg m1]
      exact good.trans ((mul_le_mul upper l1 sign (pow_nonneg (by linarith only [ap]) _)).trans_eq (pow_succ A 3).symm)
  have inverse:=inv_anti₀ (inv_pos.mpr cp) hb
  simpa only [inv_inv] using inverse

theorem quality_half (r : ℕ) (enough : 2≤r) : (1/2:ℝ)≤quality r := by
  have e:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) enough
  have ep : (1/2:ℝ)^r≤1/4 := e.trans_eq (by norm_num)
  have h : (3/4:ℝ)≤1-(1/2:ℝ)^r := by linarith only [ep]
  exact (show (1/2:ℝ)≤(3/4:ℝ)^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h 2)

theorem start_atom (lo M U r k : ℕ) (positive : 1≤lo) (size : M≤U) (mem : k∈Finset.Icc lo M) :
    quality r*(constant M/M)≤(attempt lo M U r).mean (hit k) ∧
    (attempt lo M U r).mean (hit k)≤constant M/M := by
  obtain ⟨lower,upper⟩:=Finset.mem_Icc.mp mem
  unfold attempt
  rw [interval _ _ _ _ _ lower]
  exact SharedKalaiPrecision.all M U r k (Finset.mem_Icc.mpr ⟨positive.trans lower,upper⟩) size

theorem start_rate (lo M U r : ℕ) (positive : 1≤lo) (size : M≤U) :
    let J:=((Finset.Icc lo M).card:ℝ)
    let p:=constant M/M
    let u:=(attempt lo M U r).mean FairCursorProduct.live
    quality r*J*p≤u ∧ u≤J*p := by
  dsimp only
  rw [attempt,CappedIntervalSupport.partition]
  have a:=Finset.sum_le_sum (fun k hk=>(start_atom lo M U r k positive size hk).1)
  have b:=Finset.sum_le_sum (fun k hk=>(start_atom lo M U r k positive size hk).2)
  simp only [Finset.sum_const,nsmul_eq_mul] at a b
  exact ⟨(by ring : quality r*((Finset.Icc lo M).card:ℝ)*(constant M/M)=
             ((Finset.Icc lo M).card:ℝ)*(quality r*(constant M/M))) ▸ a,b⟩

theorem intervals {lo M K r k : ℕ} (large : 3≤K) (accuracy : 2≤r) (positive : 1≤lo)
    (half : M≤2*(Finset.Icc lo M).card) (size : M≤2^(K+1)) (mem : k∈Finset.Icc lo M) :
    let J:=((Finset.Icc lo M).card:ℝ)
    let z:=(trials (attempt lo M (2^(K+1)) r) (quota K r)).mean (hit k)
    quality r*(1-(1/2:ℝ)^r)/J≤z ∧ z≤1/(quality r*J) := by
  let U:=2^(K+1)
  let A:ℝ:=(K:ℝ)+2
  let J:=((Finset.Icc lo M).card:ℝ)
  let p:=constant M/M
  let c:=attempt lo M U r
  let b:=c.mean FairFiniteRetry.miss
  let q:=quota K r
  have mpos : 0<M := positive.trans ((Finset.mem_Icc.mp mem).1.trans (Finset.mem_Icc.mp mem).2)
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr mpos
  have jp : 0<J := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,mem⟩)
  have aPos : 0<quality r := (by norm_num : (0:ℝ)<1/2).trans_le (quality_half r accuracy)
  have Mhalf : (1/2:ℝ)≤J/(M:ℝ) := (le_div_iff₀ mp).mpr (by
    have hh : (M:ℝ)≤2*J := by dsimp [J];exact_mod_cast half
    linarith only [hh])
  have Apos : 0<A := by dsimp [A];positivity
  have floor:=uniform_floor large mpos size
  obtain ⟨ls,_⟩:=start_rate lo M U r positive size
  have B:=FairFiniteRetry.ranges c
  change 0≤b ∧ 0≤c.mean FairCursorProduct.live ∧ b+c.mean FairCursorProduct.live=1 at B
  have rate : (1:ℝ)/(4*A^4)≤1-b := by
    have qr:=mul_le_mul (quality_half r accuracy) Mhalf (by norm_num) aPos.le
    have cm:=mul_le_mul qr floor (inv_nonneg.mpr (pow_nonneg Apos.le _))
          (mul_nonneg aPos.le (div_nonneg jp.le mp.le))
    have ratio : quality r*(J/(M:ℝ))*constant M=quality r*J*p := by dsimp [p];ring
    change quality r*J*p≤c.mean FairCursorProduct.live at ls
    rw [ratio] at cm
    calc 1/(4*A^4) = (1/2:ℝ)*(1/2)*(A^4)⁻¹ := by rw [one_div,mul_inv_rev];ring
         _ ≤ _ := cm.trans (ls.trans_eq (by linarith only [B.2.2]))
  have cap : (r:ℝ)≤(q:ℝ)*(1-b) := by
    have one:=mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg q)
    have eq : (q:ℝ)*(1/(4*A^4))=(r:ℝ)+1 := by dsimp [q,quota,A];push_cast;field_simp [Apos.ne'] <;> ring
    rw [eq] at one;linarith only [one]
  have arr:=start_atom lo M U r k positive size mem
  have total : quality r*J*p≤1-b ∧ 1-b≤1*J*p := by
    rw [one_mul,show 1-b=c.mean FairCursorProduct.live by linarith only [B.2.2]]
    exact start_rate lo M U r positive size
  have result:=FairFiniteRetry.normalize (P:=p) (S:=J) (U:=1) aPos zero_lt_one jp
    ⟨arr.1,by simpa using arr.2⟩ total B.1 (FairFiniteRetry.tail q r B.1 cap)
  dsimp only
  rw [retries]
  simpa only [one_mul,mul_comm (1-(1/2:ℝ)^r) (quality r)] using! result

end SharedIntervalQuota
set_option linter.hashCommand false in
#print axioms SharedIntervalQuota.intervals
