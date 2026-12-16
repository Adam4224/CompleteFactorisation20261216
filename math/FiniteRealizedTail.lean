module

public import AcceptedCountTransfer

@[expose] public section

/-! Astra 6.2. A finite realized-mean tail from a concentrated proxy and
a signed residual, with the setup likelihood kept in the accepted law. -/
noncomputable section
namespace FiniteRealizedTail
open Real FiniteExpectation OriginalFieldLaw
open scoped Classical
set_option maxHeartbeats 5300000
set_option maxRecDepth 20000

def failure (fraction μ x : ℝ) : Prop := μ=0 ∨ fraction*μ< |x-μ|

private theorem prob_le_one {Ω : Type*} (P : Law Ω) (B : Ω→Prop) : P.prob B≤1 :=
  (P.mono (f:=fun x=>if B x then 1 else 0) (g:=fun _=>1) (fun x _=>by split <;> norm_num)).trans_eq
    (P.mean_const 1)

private theorem meanAbs {Ω : Type*} (P : Law Ω) (F : Ω→ℝ) :
    |P.mean F|≤P.mean (fun x=>|F x|) := by
  have u := P.mono (f:=F) (g:=fun x=>|F x|) (fun x _=>le_abs_self _)
  have l := P.mono (f:=fun x=>(-1:ℝ)*F x) (g:=fun x=>|F x|) (fun x _=>by
    simp only [neg_one_mul];exact neg_le_abs _)
  rw [P.mean_scale,neg_one_mul] at l
  exact abs_le.mpr ⟨by linarith only [l],u⟩

private theorem meanSquare {Ω : Type*} (P : Law Ω) (F : Ω→ℝ) : (P.mean F)^2≤P.mean (fun x=>(F x)^2) := by
  let μ := P.mean F
  have h : (fun x=>(F x-μ)^2)=fun x=>(F x)^2-(2*μ)*F x+μ^2 := by funext x;ring
  have q := P.mean_nonneg (f:=fun x=>(F x-μ)^2) (fun x _=>sq_nonneg _)
  rw [h,P.mean_add,P.mean_sub,P.mean_scale,P.mean_const] at q
  change 0≤P.mean (fun x=>(F x)^2)-(2*μ)*μ+μ^2 at q
  change μ^2≤_
  nlinarith only [q]

theorem centered {Ω : Type*} (P : Law Ω) (Z U T : Ω→ℝ) {S : ℝ} (Sp : 0<S)
    (identity : ∀x,Z x=U x+T x)
    (proxy : P.mean (fun x=>|U x/S-1|)≤1/64) :
    P.prob (fun x=>failure (1/3) (P.mean Z) (Z x))≤
      P.prob (fun x=>S/64< |U x-S|)+8192*P.mean (fun x=>(T x/S)^2) := by
  let W := fun x=>T x/S
  let V := fun x=>U x/S-1
  let μ := P.mean Z
  let η := P.mean W
  let Bad := fun x=>S/64< |U x-S|
  have b0 : 0≤P.prob Bad := P.mean_nonneg (fun x _=>by split <;> norm_num)
  have w0 : 0≤P.mean (fun x=>(W x)^2) := P.mean_nonneg (fun x _=>sq_nonneg _)
  have q := meanSquare P W
  have eta (x : Ω) : Z x/S-1=V x+W x := by dsimp only [V,W];rw [identity];ring
  have center : μ/S-1=P.mean V+η := by
    have p := congrArg P.mean (funext eta)
    rw [P.mean_add] at p
    have eq : (fun x=>Z x/S-1)=fun x=>(1/S)*Z x-1 := by funext x;ring
    rw [eq,P.mean_sub,P.mean_const,P.mean_scale] at p
    simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one,μ,η] using p
  by_cases large : (1/64:ℝ)< |η|
  · have v := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/64) large.le 2
    rw [sq_abs] at v
    exact (prob_le_one P _).trans (by
      change (1:ℝ)≤P.prob Bad+8192*P.mean (fun x=>(W x)^2)
      linarith only [b0,v,q])
  have u := (meanAbs P V).trans proxy
  have m : |μ/S-1|≤1/32 := by
    rw [center]
    linarith only [abs_add_le (P.mean V) η,u,le_of_not_gt large]
  have low : (31/32:ℝ)≤μ/S := by linarith only [(abs_le.mp m).1]
  have μp : 0<μ := (div_pos_iff_of_pos_right Sp).mp ((by norm_num : (0:ℝ)<31/32).trans_le low)
  have p (x : Ω) :
      (if failure (1/3) μ (Z x) then (1:ℝ) else 0)≤(if Bad x then 1 else 0)+4096*(W x)^2 := by
    by_cases bad : Bad x
    · rw [if_pos bad]
      split
      · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
      · positivity
    rw [if_neg bad,zero_add]
    by_cases rem : (1/64:ℝ)< |W x|
    · have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/64) rem.le 2
      rw [sq_abs] at a
      split
      · linarith only [a]
      · positivity
    have quot : V x=(U x-S)/S := by dsimp only [V];field_simp [Sp.ne']
    have v : |V x|≤1/64 := by
      rw [quot,abs_div,abs_of_pos Sp]
      apply (div_le_iff₀ Sp).mpr
      change ¬S/64< |U x-S| at bad
      simpa only [div_eq_mul_inv,mul_comm,one_mul] using le_of_not_gt bad
    have det : |Z x/S-1|≤1/32 := by
      rw [eta]
      linarith only [abs_add_le (V x) (W x),v,le_of_not_gt rem]
    have tri := abs_sub_le (Z x/S) 1 (μ/S)
    rw [abs_sub_comm (1:ℝ) (μ/S)] at tri
    have good : |Z x/S-μ/S|≤(1/3:ℝ)*(μ/S) := by linarith only [det,tri,m,low]
    rw [←sub_div,abs_div,abs_of_pos Sp] at good
    have close := (div_le_iff₀ Sp).mp good
    rw [mul_assoc,div_mul_cancel₀ _ Sp.ne'] at close
    have hit : ¬failure (1/3) μ (Z x) := by
      unfold failure
      exact not_or.mpr ⟨μp.ne',not_lt.mpr close⟩
    rw [if_neg hit]
    positivity
  have h := P.mono (fun x _=>p x)
  rw [P.mean_add,P.mean_scale] at h
  change P.prob _≤P.prob Bad+4096*P.mean (fun x=>(W x)^2) at h
  exact h.trans (by change _≤P.prob Bad+8192*P.mean (fun x=>(W x)^2);linarith only [w0])

theorem accepted {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ) (nonneg : 0≤P.mean Z)
    (shift : |(conditioned P A).mean Z-P.mean Z|≤P.mean Z/9) :
    P.prob A*(conditioned P A).prob (fun x=>failure (1/2) ((conditioned P A).mean Z) (Z x))≤
      P.prob (fun x=>failure (1/3) (P.mean Z) (Z x)) := by
  let μ := P.mean Z
  let ν := (conditioned P A).mean Z
  apply (AcceptedCountTransfer.restrict_test P A _).trans
  apply P.prob_mono
  intro x _ event
  change failure (1/2) ν (Z x) at event
  by_cases h : μ=0
  · exact Or.inl h
  have μp := nonneg.lt_of_ne (Ne.symm h)
  have νL : (8/9:ℝ)*μ≤ν := by
    have q := (abs_le.mp shift).1
    change -(μ/9)≤ν-μ at q
    linarith only [q]
  have νp := (mul_pos (by norm_num : (0:ℝ)<8/9) μp).trans_le νL
  have large : (1/2:ℝ)*ν< |Z x-ν| := (show ν=0 ∨ (1/2:ℝ)*ν< |Z x-ν| from event).resolve_left νp.ne'
  have tri := abs_sub_le (Z x) μ ν
  rw [abs_sub_comm μ ν] at tri
  exact Or.inr (by linarith only [large,tri,shift,νL])

end FiniteRealizedTail
#print axioms FiniteRealizedTail.centered
#print axioms FiniteRealizedTail.accepted
