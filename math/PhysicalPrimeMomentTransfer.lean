module

public import PhysicalUnmarkedLaw

@[expose] public section

/-! Astra 6.2. Transfer of first and second moments from the bounded rational field centre. -/
noncomputable section
namespace PhysicalPrimeMomentTransfer
open Real FiniteExpectation
open scoped Classical
set_option maxHeartbeats 400000

theorem compare {Ω : Type*} (P : Law Ω) (X b : Ω→ℝ) (ε : ℝ) (ep : 0≤ε)
    (bound : ∀x∈P.support,|b x|≤2) (error : P.mean (fun x=>(X x-b x)^2)≤ε^2) :
    |P.mean X-P.mean b|≤ε ∧
      |P.mean (fun x=>(X x)^2)-P.mean (fun x=>(b x)^2)|≤ε^2+4*ε:=by
  let f:=fun x=>X x-b x
  have j:=P.jensen 2 (fun x=>|f x|) (fun _ _=>abs_nonneg _)
  simp only [sq_abs] at j
  have h0 : 0≤P.mean (fun x=>|f x|):=P.mean_nonneg (fun _ _=>abs_nonneg _)
  have small : P.mean (fun x=>|f x|)≤ε:=by
    have sq : (P.mean (fun x=>|f x|))^2≤ε^2:=j.trans error
    nlinarith only [sq,ep,h0]
  have mean : |P.mean X-P.mean b|≤ε:=by
    rw [←P.mean_sub];exact (P.abs_mean f).trans small
  have each (x) (hx : x∈P.support) : |(X x)^2-(b x)^2|≤(f x)^2+4*|f x|:=by
    have split : (X x)^2-(b x)^2=(f x)^2+2*b x*f x:=by dsimp only [f];ring
    rw [split]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (bound x hx) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)) (abs_nonneg _)) _
  have price:=P.mono each
  rw [P.mean_add,P.mean_scale] at price
  refine ⟨mean,?_⟩
  rw [←P.mean_sub]
  exact (P.abs_mean _).trans (price.trans (add_le_add error (mul_le_mul_of_nonneg_left small (by norm_num))))

theorem ratioRadius (u v ε : ℝ) (up : 0<u) (ep : 0<ε) :
    ∃h : ℝ,0<h ∧ ∀a b : ℝ,|a-u|≤h → |b-v|≤h → |b/a^2-v/u^2|≤ε:=by
  let f:=fun x : ℝ×ℝ=>x.2/x.1^2
  have cont : ContinuousAt f (u,v):=continuousAt_snd.div (continuousAt_fst.pow 2) (pow_ne_zero 2 up.ne')
  obtain ⟨d,dp,localFit⟩:=Metric.continuousAt_iff.mp cont ε ep
  refine ⟨d/2,half_pos dp,?_⟩
  intro a b ha hb
  have dd : dist (a,b) (u,v)<d:=by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff];exact ⟨ha.trans_lt (half_lt_self dp),hb.trans_lt (half_lt_self dp)⟩
  exact (localFit dd).le

end PhysicalPrimeMomentTransfer
#print axioms PhysicalPrimeMomentTransfer.compare
#print axioms PhysicalPrimeMomentTransfer.ratioRadius
