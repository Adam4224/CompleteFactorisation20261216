module

public import OriginalMainOrdinaryWindows

@[expose] public section

/-! Astra 6.2. Native finite progression lifting from each divided parent
into the original complete weighted band count. -/
noncomputable section
namespace CompleteBandScalarInjection

open Real Finset
open scoped Classical BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem dividedResidue {p h : ℕ} (cop : p.Coprime h) (v : ℤ) :
    ∃w a : ℤ,(p:ℤ)*w=v+(h:ℤ)*a ∧
      (IsCoprime v (h:ℤ) → IsCoprime w (h:ℤ)) := by
  obtain ⟨l,r,eq⟩ := cop.isCoprime
  refine ⟨l*v,-r*v,?_,?_⟩
  · linear_combination v*eq
  · intro hv
    have c : IsCoprime l (h:ℤ) := ⟨p,r,by linear_combination eq⟩
    exact c.mul_left hv

theorem inject {p h : ℕ} (pp : 0<p) (hp : 0<h) {v w a : ℤ}
    (anchor : (p:ℤ)*w=v+(h:ℤ)*a) (T c : ℝ) (y : ℕ) :
    (∑i∈GaussianSlice.window (T/(p:ℝ)) h w (c/p) 4,
      ScalarPopulations.ordinary y (PhysicalCentralRows.physical w h i).natAbs)≤
    ∑i∈GaussianSlice.window T h v c 4,if ScalarPopulations.hit y p (PhysicalCentralRows.physical v h i).natAbs
      then (1:ℝ) else 0 := by
  let L := GaussianSlice.window (T/(p:ℝ)) h w (c/p) 4
  let J := GaussianSlice.window T h v c 4
  let f := fun i : ℤ => a+(p:ℤ)*i
  let value := fun i : ℤ => PhysicalCentralRows.physical v h i
  let val := fun i : ℤ => PhysicalCentralRows.physical w h i
  let F := fun i : ℤ => if ScalarPopulations.hit y p (value i).natAbs then (1:ℝ) else 0
  have map (i : ℤ) : value (f i)=(p:ℤ)*val i := by
    dsimp only [PhysicalCentralRows.physical,value,val,f]
    linear_combination -anchor
  have one : Function.Injective f := by
    intro i j eq
    exact (mul_right_inj' (Int.natCast_ne_zero.mpr pp.ne')).mp (add_left_cancel eq)
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have sub : L.image f⊆J := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have t := (GaussianSlice.windowIff hr _).mp hi
    apply (GaussianSlice.windowIff hr _).mpr
    have cast := congrArg (fun a : ℤ => (a:ℝ)) (map i)
    dsimp only [value,val,PhysicalCentralRows.physical] at cast
    push_cast at cast
    change |(v:ℝ)+(h:ℝ)*(f i:ℝ)-c|≤4*T
    rw [cast,show (p:ℝ)*((w:ℝ)+(h:ℝ)*(i:ℝ))-c=
      (p:ℝ)*((w:ℝ)+(h:ℝ)*(i:ℝ)-c/p) by field_simp [pr.ne'] <;> ring,abs_mul,abs_of_pos pr]
    have t' := mul_le_mul_of_nonneg_left t pr.le
    change (p:ℝ)*|((w:ℝ)+(h:ℝ)*(i:ℝ))-c/p|≤_ at t'
    exact t'.trans_eq (by field_simp [pr.ne'])
  have term (i : ℤ) : F (f i)=ScalarPopulations.ordinary y (val i).natAbs := by
    dsimp only [F]
    rw [map,Int.natAbs_mul,Int.natAbs_natCast]
    unfold ScalarPopulations.hit ScalarPopulations.ordinary
    simp only [Nat.mul_div_cancel_left _ pp,dvd_mul_right,true_and]
  change (∑i∈L,ScalarPopulations.ordinary y (val i).natAbs)≤∑i∈J,F i
  have z : (∑i∈L.image f,F i)=∑i∈L,ScalarPopulations.ordinary y (val i).natAbs := by
    rw [sum_image one.injOn]
    exact sum_congr rfl (fun i _ => term i)
  rw [←z]
  exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by dsimp only [F];split <;> norm_num)

theorem completeCore {J : Finset ℕ} (wt : ℕ→ℝ) (wp : ∀p∈J,0≤wt p)
    (h y : ℕ) (v : ℤ) (T c δ : ℝ) (d : ℕ→ℝ) (cover : ∀p∈J,p.Prime)
    (hp : 0<h) :
    let P := J.filter (fun p => ¬p∣h)
    (∀p∈P,∀w a : ℤ,(p:ℤ)*w=v+(h:ℤ)*a →
      δ*d p*((T/(p:ℝ))/h)≤
        ∑i∈GaussianSlice.window (T/(p:ℝ)) h w (c/p) 4,
          ScalarPopulations.ordinary y (PhysicalCentralRows.physical w h i).natAbs) →
    δ*(T/h)*(∑p∈P,wt p*d p/p)≤
      ∑i∈GaussianSlice.window T h v c 4,
        ScalarPopulations.marked y J wt (PhysicalCentralRows.physical v h i).natAbs := by
  intro P point
  let H := GaussianSlice.window T h v c 4
  let Hit p i := if ScalarPopulations.hit y p (PhysicalCentralRows.physical v h i).natAbs then (1:ℝ) else 0
  have lower (p : ℕ) (pp : p∈P) : δ*(T/h)*(wt p*d p/p)≤wt p*(∑i∈H,Hit p i) := by
    obtain ⟨ps,nd⟩ := mem_filter.mp pp
    have pr := cover p ps
    obtain ⟨u,a,hold,_⟩ := dividedResidue (pr.coprime_iff_not_dvd.mpr nd) v
    have row := (point p pp u a hold).trans (inject pr.pos hp hold T c y)
    exact (by ring : δ*(T/h)*(wt p*d p/p)=wt p*(δ*d p*((T/(p:ℝ))/h))).le.trans
      (mul_le_mul_of_nonneg_left row (wp p ps))
  rw [mul_sum]
  refine (sum_le_sum lower).trans ?_
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p pj _ =>
    mul_nonneg (wp p pj) (sum_nonneg (fun i _ => by dsimp only [Hit];split <;> norm_num)))).trans_eq
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold ScalarPopulations.marked
  apply sum_congr rfl
  intro p _
  dsimp only [Hit]
  split <;> simp_all

end CompleteBandScalarInjection

#print axioms CompleteBandScalarInjection.dividedResidue
#print axioms CompleteBandScalarInjection.completeCore
