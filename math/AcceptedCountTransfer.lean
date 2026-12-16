module

public import OriginalFieldLaw

@[expose] public section

/-! Astra 6.2. Exact recentering for the finite coefficient experiment
after field and probe acceptance on a root-marked rational fibre.
The bounds apply to dependent acceptance and to all bounded counts. -/
noncomputable section
namespace AcceptedCountTransfer
open FiniteExpectation OriginalFieldLaw Finset
open scoped Classical BigOperators

variable {Ω : Type*} (p : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ)

theorem complement : p.prob A+p.prob (fun x=>¬A x)=1 := by
  rw [Law.prob,Law.prob,←p.mean_add]
  apply Eq.trans _ (p.mean_const 1)
  apply p.congr
  intro x _
  by_cases h : A x <;> simp [h]

private theorem split_mean : p.mean Z=p.mean (keep A Z)+p.mean (keep (fun x=>¬A x) Z) := by
  rw [←p.mean_add]
  apply p.congr
  intro x _
  by_cases h : A x <;> simp [keep,h]

theorem shift {M : ℝ} (z0 : ∀x∈p.support,0≤Z x) (z1 : ∀x∈p.support,Z x≤M) :
    p.prob A * |(conditioned p A).mean Z-p.mean Z| ≤ (1-p.prob A)*M := by
  let δ:=p.prob (fun x=>¬A x)
  have comp:=complement p A
  have δ0 : 0≤δ := p.mean_nonneg (fun x _=>by dsimp [δ];split <;> norm_num)
  have a0 : 0≤p.prob A := p.mean_nonneg (fun x _=>by split <;> norm_num)
  have mu0 := p.mean_nonneg z0
  have mu1 : p.mean Z≤M := (p.mono z1).trans_eq (p.mean_const M)
  have lost0 : 0≤p.mean (keep (fun x=>¬A x) Z) := p.mean_nonneg (by
    intro x hx
    unfold keep
    split
    · exact z0 x hx
    · exact le_rfl)
  have lost1 : p.mean (keep (fun x=>¬A x) Z)≤M*δ := by
    change _≤M*p.mean _
    rw [←p.mean_scale]
    apply p.mono
    intro x hx
    by_cases h : A x <;> simp [keep,h,z1 x hx]
  have dec := (split_mean p A Z).trans (congrArg (·+p.mean (keep (fun x=>¬A x) Z))
    (conditionalIntegral p A Z).symm)
  have id : p.prob A*((conditioned p A).mean Z-p.mean Z)=δ*p.mean Z-p.mean (keep (fun x=>¬A x) Z) := by
    have dc : δ=1-p.prob A := by dsimp [δ];linarith only [comp]
    rw [dc,mul_sub,sub_mul,one_mul]
    change p.mean Z=p.prob A*(conditioned p A).mean Z+p.mean (keep (fun x=>¬A x) Z) at dec
    linarith only [dec]
  rw [←abs_of_nonneg a0,←abs_mul,abs_of_nonneg a0,id]
  have delta : 1-p.prob A=δ := by dsimp [δ];linarith only [comp]
  rw [delta]
  exact abs_le.mpr ⟨by nlinarith only [lost1,mul_nonneg δ0 mu0],
    by linarith only [lost0,mul_le_mul_of_nonneg_left mu1 δ0]⟩

theorem restrict_test (E : Ω→Prop) : p.prob A*(conditioned p A).prob E≤p.prob E := by
  change p.prob A*(conditioned p A).mean (fun x=>if E x then 1 else 0)≤p.prob E
  rw [conditionalIntegral]
  apply p.mono
  intro x _
  by_cases a : A x <;> by_cases e : E x <;> simp [keep,a,e]

theorem half_tail {M : ℝ} (z0 : ∀x∈p.support,0≤Z x) (z1 : ∀x∈p.support,Z x≤M)
    (a0 : 0<p.prob A) (room : (1-p.prob A)*M≤p.prob A*(p.mean Z/9)) :
    p.prob A*(conditioned p A).prob
      (fun x=>(conditioned p A).mean Z/2< |Z x-(conditioned p A).mean Z|)≤
    p.prob (fun x=>p.mean Z/3< |Z x-p.mean Z|) := by
  have move := (mul_le_mul_iff_right₀ a0).mp ((shift p A Z z0 z1).trans room)
  apply (restrict_test p A _).trans
  apply p.prob_mono
  intro x _ far
  have triangle := abs_sub_le (Z x) (p.mean Z) ((conditioned p A).mean Z)
  rw [abs_sub_comm (p.mean Z) ((conditioned p A).mean Z)] at triangle
  have lower := (abs_le.mp move).1
  linarith only [far,triangle,move,lower]

theorem square_restriction : p.prob A*(conditioned p A).mean (fun x=>(Z x)^2)≤
      p.mean (fun x=>(Z x)^2) := by
  rw [conditionalIntegral]
  apply p.mono
  intro x _
  unfold keep
  split
  · exact le_rfl
  · exact sq_nonneg _
theorem relative_second {M : ℝ} (z0 : ∀x∈p.support,0≤Z x) (z1 : ∀x∈p.support,Z x≤M)
    (a0 : 0<p.prob A) (room : (1-p.prob A)*M≤p.prob A*(p.mean Z/9)) :
    p.prob A*((conditioned p A).mean (fun x=>(Z x)^2)/((conditioned p A).mean Z)^2)≤
      (81/64:ℝ)*(p.mean (fun x=>(Z x)^2)/(p.mean Z)^2) := by
  have move := (mul_le_mul_iff_right₀ a0).mp ((shift p A Z z0 z1).trans room)
  have mn := p.mean_nonneg z0
  have sn := p.mean_nonneg (f:=fun x=>(Z x)^2) (fun x _=>sq_nonneg _)
  by_cases hz : p.mean Z=0
  · have az : (conditioned p A).mean Z=0 := by
      rw [hz,zero_div,sub_zero] at move
      exact abs_eq_zero.mp (le_antisymm move (abs_nonneg _))
    simp [hz,az]
  have mp : 0<p.mean Z := lt_of_le_of_ne mn (Ne.symm hz)
  have low : (8/9:ℝ)*p.mean Z≤(conditioned p A).mean Z := by linarith only [(abs_le.mp move).1]
  have lp : 0<(8/9:ℝ)*p.mean Z := mul_pos (by norm_num) mp
  rw [←mul_div_assoc]
  calc
    _ ≤ p.mean (fun x=>(Z x)^2)/((conditioned p A).mean Z)^2 :=
      div_le_div_of_nonneg_right (square_restriction p A Z) (sq_nonneg _)
    _ ≤ p.mean (fun x=>(Z x)^2)/((8/9:ℝ)*p.mean Z)^2 :=
      div_le_div_of_nonneg_left sn (sq_pos_of_pos lp) (pow_le_pow_left₀ lp.le low 2)
    _ = _ := by field_simp;ring

end AcceptedCountTransfer
