module

public import MainPrivateQuotaRun
public import MainPrivateJointSign

@[expose] public section

/-! Astra 6.2. The genuine completed physical array has the exact
Bernoulli count and variance for any predicate on a sampled class. -/
noncomputable section
namespace MainPrivateOriginalMoments
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open KalaiPhysicalFilter KalaiPhysicalPrivateRow MainPrivateJointSign MainPrivateStoppedClassLaw
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

def mean {n k : ℕ} (hK : cap (u*v)≤2^k) (f : (Fin n→Classes u v)→ℝ) : ℝ :=
  ∑ t,arrayMass hK t*f t

theorem mean_mono {n k : ℕ} (hK : cap (u*v)≤2^k) {f g : (Fin n→Classes u v)→ℝ}
    (le : ∀ t,f t≤g t) : mean hK f≤mean hK g := by
  unfold mean
  exact sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (le t) (array_nonneg hK t))

theorem mean_const {n k : ℕ} (hK : cap (u*v)≤2^k) (c : ℝ) :
    mean (n:=n) hK (fun _ => c)=c := by
  have pos : 0 < Fintype.card (Fin n→Classes u v) := Fintype.card_pos
  simp_rw [mean,physical_array_uniform,sum_const,card_univ,nsmul_eq_mul]
  have nonzero : (Fintype.card (Fin n→Classes u v):ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp [nonzero]
  congr 3 <;> exact Subsingleton.elim _ _

theorem mean_mul {n k : ℕ} (hK : cap (u*v)≤2^k) (c : ℝ) (f : (Fin n→Classes u v)→ℝ) :
    mean hK (fun t => c*f t)=c*mean hK f := by
  unfold mean
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  ring

theorem mean_add {n k : ℕ} (hK : cap (u*v)≤2^k) (f g : (Fin n→Classes u v)→ℝ) :
    mean hK (fun t => f t+g t)=mean hK f+mean hK g := by
  unfold mean
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  ring

theorem mean_congr {n k : ℕ} (hK : cap (u*v)≤2^k) {f g : (Fin n→Classes u v)→ℝ}
    (eq : ∀ t,f t=g t) : mean hK f=mean hK g :=
  congrArg (mean hK) (funext eq)

theorem event_mean {n k : ℕ} (hK : cap (u*v)≤2^k) (A : (Fin n→Classes u v)→Prop) :
    physicalEventMass hK A=mean hK (fun t => (MainPrivateCounterReserve.debit (A t):ℝ)) := by
  unfold physicalEventMass mean
  apply sum_congr (by ext x; simp only [mem_univ])
  intro t _
  by_cases h : A t <;> simp [MainPrivateCounterReserve.debit,h]

private theorem array_split {n k : ℕ} (hK : cap (u*v)≤2^k) (t : Fin (n+1)→Classes u v) :
    arrayMass hK t = pointWeight hK (t 0)*arrayMass hK (fun i : Fin n=>t i.succ) := by
  unfold arrayMass pointWeight
  exact Fin.prod_univ_succ _

private def split {α : Type*} (n : ℕ) : (Fin (n+1) → α) ≃ α × (Fin n → α) where
  toFun t := (t 0,fun i => t i.succ)
  invFun pair := @Fin.cons n (fun _ => α) pair.1 pair.2
  left_inv t := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  right_inv pair := by
    apply Prod.ext
    · exact @Fin.cons_zero n (fun _ => α) pair.1 pair.2
    · funext i
      exact @Fin.cons_succ n (fun _ => α) pair.1 pair.2 i

theorem mean_joint {n k : ℕ} (hK : cap (u*v)≤2^k)
    (f : Classes u v → (Fin n→Classes u v) → ℝ) :
    mean hK (fun t : Fin (n+1)→Classes u v => f (t 0) (fun i=>t i.succ)) =
      ∑ c : Classes u v,pointWeight hK c*mean hK (f c) := by
  unfold mean
  let w (p : Classes u v × (Fin n → Classes u v)) :=
    pointWeight hK p.1*(arrayMass hK p.2*f p.1 p.2)
  have e := Fintype.sum_equiv (split (α:=Classes u v) n)
    (fun t => arrayMass hK t * f (t 0) (fun i => t i.succ)) w
  have e' := e (by
    intro t
    simp only [w,split,Equiv.coe_fn_mk]
    rw [array_split hK t,mul_assoc])
  calc
    _ = ∑ p, w p := by
      refine Eq.trans (Finset.sum_congr (by ext x; simp only [mem_univ]) (fun _ _ => rfl)) e'
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      rw [mul_sum]

theorem point_univ {k : ℕ} (hK : cap (u*v)≤2^k) : (∑ c : Classes u v,pointWeight hK c)=1 := by
  have h := mean_joint hK (n:=0) (fun _ _ => (1:ℝ))
  simpa only [mean_const,mul_one] using h.symm

theorem point_event {k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) :
    (∑ c : Classes u v,pointWeight hK c * (MainPrivateCounterReserve.debit (p c):ℝ)) =
      singleMass hK p := by
  unfold singleMass
  apply sum_congr rfl
  intro c _
  by_cases h : p c <;> simp [MainPrivateCounterReserve.debit,h,pointWeight]

open MainPrivateCounterReserve

private def center {k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) (c : Classes u v) : ℝ :=
  (debit (p c):ℝ)-singleMass hK p

private def centered {n k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop)
    (t : Fin n → Classes u v) : ℝ :=
  (MainPrivateQuotaRun.count p t : ℝ) - (n:ℝ)*singleMass hK p

private theorem centered_succ {n k : ℕ} (hK : cap (u*v)≤2^k)
    (p : Classes u v→Prop) (t : Fin (n+1) → Classes u v) :
    centered hK p t=center hK p (t 0)+centered hK p (fun i=>t i.succ) := by
  simp only [centered,MainPrivateQuotaRun.count_succ,Nat.cast_add,Nat.cast_one,center]
  ring

private theorem center_first {k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) :
    (∑ c,pointWeight hK c*center hK p c)=0 := by
  simp only [center,mul_sub,sum_sub_distrib,point_event,←sum_mul,point_univ,one_mul,sub_self]

private theorem center_second {k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) :
    (∑ c,pointWeight hK c*(center hK p c)^2)=singleMass hK p*(1-singleMass hK p) := by
  let q := singleMass hK p
  have expand (c : Classes u v) :
      pointWeight hK c*(center hK p c)^2 =
        (1-2*q)*(pointWeight hK c*(debit (p c):ℝ))+q^2*pointWeight hK c := by
    change pointWeight hK c*((debit (p c):ℝ)-q)^2 = _
    by_cases h : p c <;> simp only [debit,h,ite_true,ite_false,Nat.cast_one,Nat.cast_zero] <;> ring
  simp_rw [expand,sum_add_distrib,←mul_sum,point_event,point_univ]
  dsimp only [q]
  ring

private theorem centered_first {k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) :
    ∀ n,mean hK (fun t : Fin n→Classes u v => centered hK p t)=0 := by
  intro n
  induction n with
  | zero =>
    have h (t : Fin 0→Classes u v) : centered hK p t=0 := by simp [centered,MainPrivateQuotaRun.count]
    simp only [h,mean_const]
  | succ n ih =>
    calc
      _ = mean hK (fun t : Fin (n+1)→Classes u v =>
          center hK p (t 0)+centered hK p (fun i=>t i.succ)) :=
        mean_congr hK (centered_succ hK p)
      _ = ∑ c,pointWeight hK c*mean hK (fun t : Fin n→Classes u v => center hK p c+centered hK p t) :=
        mean_joint hK (fun c t => center hK p c+centered hK p t)
      _ = 0 := by simp only [mean_add,mean_const,ih,add_zero,center_first]

theorem count_first {n k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) :
    mean hK (fun t : Fin n→Classes u v => (MainPrivateQuotaRun.count p t:ℝ)) =
      (n:ℝ)*singleMass hK p := by
  let q := (n:ℝ)*singleMass hK p
  have h (t : Fin n→Classes u v) : (MainPrivateQuotaRun.count p t:ℝ) = centered hK p t+q := by
    exact (sub_add_cancel _ _).symm
  rw [mean_congr hK h,mean_add,centered_first,mean_const,zero_add]

theorem count_second_centered {k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) :
    ∀ n,mean hK (fun t : Fin n→Classes u v =>
      ((MainPrivateQuotaRun.count p t:ℝ)-(n:ℝ)*singleMass hK p)^2) =
        (n:ℝ)*singleMass hK p*(1-singleMass hK p) := by
  intro n
  change mean hK (fun t : Fin n→Classes u v => (centered hK p t)^2)=_
  induction n with
  | zero =>
    have h (t : Fin 0→Classes u v) : centered hK p t=0 := by simp [centered,MainPrivateQuotaRun.count]
    simp only [h,zero_pow (by decide : (2:ℕ)≠0),mean_const,Nat.cast_zero,zero_mul]
  | succ n ih =>
    let q := singleMass hK p
    have middle (c : Classes u v) :
        mean hK (fun t : Fin n→Classes u v => (center hK p c+centered hK p t)^2) =
          (center hK p c)^2 + (n:ℝ)*q*(1-q) := by
      calc
        _ = mean hK (fun t : Fin n→Classes u v =>
            (center hK p c)^2+((2*center hK p c)*centered hK p t+(centered hK p t)^2)) := by
          apply mean_congr hK
          intro t
          ring
        _ = _ := by
          rw [mean_add,mean_const,mean_add,mean_mul,centered_first,ih,mul_zero,zero_add]
    calc
      _ = mean hK (fun t : Fin (n+1)→Classes u v =>
          (center hK p (t 0)+centered hK p (fun i=>t i.succ))^2) :=
        mean_congr hK (fun t => congrArg (fun x : ℝ => x^2) (centered_succ hK p t))
      _ = ∑ c,pointWeight hK c*
          mean hK (fun t : Fin n→Classes u v => (center hK p c+centered hK p t)^2) :=
        mean_joint hK (fun c t => (center hK p c+centered hK p t)^2)
      _ = _ := by
        simp_rw [middle,mul_add,sum_add_distrib,←sum_mul,point_univ,one_mul,center_second]
        push_cast
        dsimp only [q]
        ring

end MainPrivateOriginalMoments
