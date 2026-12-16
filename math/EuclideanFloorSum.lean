module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Integer floor-sum reciprocity used to count a raw
congruence strip without traversing its denominator interval. -/
namespace EuclideanFloorSum

open Finset
open scoped BigOperators

def spec (h m a c : ℕ) := ∑j ∈ range h, (a*j+c)/m

private theorem countLT {h s : ℕ} (fit : s≤h) :
    (∑i ∈ range h, if i<s then 1 else 0)=s := by
  rw [←Finset.sum_filter]
  have eq : (range h).filter (fun i=>i<s)=range s := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp [eq]

theorem reciprocal {h m a c : ℕ} (ap : 0<a) (mp : 0<m) (cm : c<m) :
    spec h m a c=spec ((a*h+c)/m) a m ((a*h+c)%m) := by
  let Y:=a*h+c
  let u:=Y/m
  have left : spec h m a c=
      ∑j ∈ range h,∑k ∈ range u, if m*(k+1)≤a*j+c then 1 else 0 := by
    unfold spec
    apply sum_congr rfl
    intro j inJ
    have jh := (mem_range.mp inJ).le
    have ok : (a*j+c)/m≤u := Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a jh) c)
    have term (k : ℕ) : m*(k+1)≤a*j+c ↔ k<(a*j+c)/m := by
      rw [Nat.mul_comm,(Nat.le_div_iff_mul_le mp).symm]
      omega
    simpa only [term] using (countLT ok).symm
  have right (k : ℕ) (hk : k∈range u) :
      (∑j ∈ range h, if m*(k+1)≤a*j+c then 1 else 0)=(Y-m*(k+1))/a := by
    rw [←sum_range_reflect (fun j=>if m*(k+1)≤a*j+c then (1:ℕ) else 0) h]
    have km : m≤m*(k+1) := (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (Nat.succ_pos _))
    have below : (Y-m*(k+1))/a≤h := by
      apply Nat.div_le_of_le_mul
      have b : Y-m*(k+1)≤a*h := by have nz : 0≤a*h := Nat.zero_le _; dsimp only [Y]; omega
      simpa only [Nat.mul_comm] using b
    have term (j : ℕ) (hj : j∈range h) :
        m*(k+1)≤a*(h-1-j)+c ↔ j<(Y-m*(k+1))/a := by
      have jh := mem_range.mp hj
      have sum : (h-1-j)+(j+1)=h := by omega
      have ar : a*((h-1-j)+(j+1))=a*h := congrArg (a*·) sum
      rw [Nat.mul_add] at ar
      have hh : m*(k+1)≤Y :=
        (Nat.mul_comm m (k+1)).symm ▸ (Nat.le_div_iff_mul_le mp).mp (Nat.succ_le_of_lt (mem_range.mp hk))
      rw [show j<(Y-m*(k+1))/a ↔ j+1≤(Y-m*(k+1))/a from Iff.rfl,
        Nat.le_div_iff_mul_le ap]
      change _↔(j+1)*a≤a*h+c-m*(k+1)
      rw [Nat.mul_comm (j+1) a]
      dsimp only [Y] at hh
      omega
    calc
      (∑j ∈ range h, if m*(k+1)≤a*(h-1-j)+c then (1:ℕ) else 0) =
          ∑j ∈ range h,if j<(Y-m*(k+1))/a then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro j hj
        exact if_congr (term j hj) rfl rfl
      _ = _ := countLT below
  rw [left,sum_comm]
  change (∑k ∈ range u, ∑j ∈ range h, if m*(k+1)≤a*j+c then (1:ℕ) else 0)=spec u a m (Y%m)
  have step : (∑k ∈ range u, ∑j ∈ range h, if m*(k+1)≤a*j+c then (1:ℕ) else 0) =
      ∑k ∈ range u,(Y-m*(k+1))/a := sum_congr rfl right
  rw [step,←sum_range_reflect (fun k=>(Y-m*(k+1))/a) u]
  unfold spec
  apply sum_congr rfl
  intro k hk
  have now : (u-1-k+1)+k=u := by have := mem_range.mp hk;omega
  have cst : m*((u-1-k+1)+k)=m*u := congrArg (m*·) now
  rw [Nat.mul_add] at cst
  have div := Nat.mod_add_div Y m
  change Y%m+m*u=Y at div
  have expanded : Y=m*(u-1-k+1)+(m*k+Y%m) := by
    rw [←Nat.add_assoc,cst,Nat.add_comm (m*u)]
    exact div.symm
  have eq : Y-m*(u-1-k+1)=m*k+Y%m := by
    calc
      _ = (m*(u-1-k+1)+(m*k+Y%m))-m*(u-1-k+1) := congrArg (fun z=>z-m*(u-1-k+1)) expanded
      _ = _ := Nat.add_sub_cancel_left _ _
  rw [eq]

/-- The contribution of the quotient parts is evaluated in constant
many arithmetic operations before the reciprocal step. -/
def linear (h m a c : ℕ) := (a/m)*(h*(h-1)/2)+(c/m)*h

theorem normalize {h m a c : ℕ} (mp : 0<m) :
    spec h m a c=linear h m a c+spec h m (a%m) (c%m) := by
  have point (j : ℕ) : (a*j+c)/m=((a%m)*j+c%m)/m+(a/m)*j+c/m := by
    have split : a*j+c=((a%m)*j+c%m)+m*((a/m)*j+c/m) := calc
      _ = (a%m+m*(a/m))*j+(c%m+m*(c/m)) :=
        congrArg₂ (fun x y=>x*j+y) (Nat.mod_add_div a m).symm (Nat.mod_add_div c m).symm
      _ = _ := by ring
    rw [split,Nat.add_mul_div_left _ _ mp,Nat.add_assoc]
  unfold spec linear
  simp only [point,sum_add_distrib,←Finset.mul_sum,sum_const,card_range,nsmul_eq_mul]
  have weighted : (∑j ∈ range h, a/m*j)=a/m*(∑j ∈ range h,j) := (Finset.mul_sum ..).symm
  rw [weighted,sum_range_id,Nat.mul_comm (c/m) h,Nat.add_assoc]
  exact Nat.add_comm _ _

def eval (h m a c : ℕ) : ℕ :=
  if m=0 then 0 else
  let b:=a%m
  let d:=c%m
  let y:=b*h+d
  if b=0 then linear h m a c
  else linear h m a c+eval (y/m) b m (y%m)
termination_by m
decreasing_by
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))

theorem correct (h m a c : ℕ) : eval h m a c=spec h m a c := by
  induction m using Nat.strong_induction_on generalizing h a c with
  | ind m ih =>
    rw [eval]
    by_cases m0 : m=0
    · subst m
      simp [spec]
    · have mp := Nat.pos_of_ne_zero m0
      simp only [if_neg m0]
      by_cases a0 : a%m=0
      · rw [if_pos a0,normalize mp]
        simp only [spec,a0,zero_mul,zero_add,Nat.div_eq_of_lt (Nat.mod_lt _ mp),sum_const_zero,add_zero]
      · rw [if_neg a0,normalize mp,reciprocal (Nat.pos_of_ne_zero a0) mp (Nat.mod_lt _ mp)]
        exact congrArg (fun t=>linear h m a c+t) (ih (a%m) (Nat.mod_lt _ mp) _ _ _)

private theorem remainderHalf {m r : ℕ} (rp : 0<r) (rlt : r<m) : 2*(m%r)<m := by
  have rmr := Nat.mod_lt m rp
  by_cases short : 2*r≤m
  · exact (Nat.mul_lt_mul_of_pos_left rmr (by decide : (0:ℕ)<2)).trans_le short
  · have one : 1≤m/r := (Nat.le_div_iff_mul_le rp).mpr (by rw [Nat.one_mul];exact rlt.le)
    have ge := Nat.mul_le_mul_left r one
    have eq := Nat.mod_add_div m r
    have nm : 0≤r*(m/r) := Nat.zero_le _
    rw [Nat.mul_one] at ge
    omega

private theorem sizeSmaller {r m : ℕ} (h : 2*r<m) : r.size<m.size := by
  have pos : 0<m.size := Nat.size_pos.mpr ((Nat.zero_le _).trans_lt h)
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have up := h.trans (Nat.lt_size_self m)
  rw [hv,pow_succ,Nat.mul_comm (2^v) 2] at up
  have rfit : r<2^v := Nat.lt_of_mul_lt_mul_left up
  exact hv ▸ Nat.lt_succ_of_le (Nat.size_le.mpr rfit)

def swaps (m a : ℕ) : ℕ :=
  if m=0 then 0 else if a%m=0 then 0 else 1+swaps (a%m) m
termination_by m
decreasing_by
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))

/-- With binary Euclidean division there are at most twice the modulus
bit length many nonterminal calls. -/
theorem swapBound (m a : ℕ) : swaps m a≤m.size+(a%m).size := by
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    rw [swaps]
    by_cases m0 : m=0
    · simp [m0]
    · by_cases za : a%m=0
      · simp [m0,za]
      · simp only [if_neg m0,if_neg za]
        have lt := Nat.mod_lt a (Nat.pos_of_ne_zero m0)
        have deeper := ih (a%m) lt m
        have save := sizeSmaller (remainderHalf (Nat.pos_of_ne_zero za) lt)
        omega

theorem logarithmic (m a : ℕ) : swaps m a≤2*m.size := by
  by_cases m0 : m=0
  · rw [swaps,if_pos m0]; exact Nat.zero_le _
  · have rm : (a%m).size≤m.size := Nat.size_le_size (Nat.mod_lt a (Nat.pos_of_ne_zero m0)).le
    have cap := swapBound m a
    omega
end EuclideanFloorSum
