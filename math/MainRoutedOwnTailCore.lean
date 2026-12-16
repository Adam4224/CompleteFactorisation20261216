module

public import FifthOwnFieldCount

@[expose] public section

/-! Astra 6.2. Center the completed count at its true original finite
mean. The source supplies a signed square and first moment of excess. -/
noncomputable section
namespace MainRoutedOwnTailCore
open Filter Real Finset FifthOwnFieldCount
open scoped Classical BigOperators

set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

theorem finiteTail {σ j d : ℕ} (big : 64≤j) (sp : 0<σ) (dim : d≤j)
    (S : ℝ) (S0 : 0<S) (Z U R W : (Fin d→ℤ)→ℝ)
    (decomp : ∀a,Z a=U a+R a) (nonnegative : ∀a,0≤W a)
    (center : ∀a,|U a-S|≤S/64+W a) :
    let μ := finiteMean σ j d Z
    let M := finiteMean σ j d (fun a => (R a)^2)
    let B := finiteMean σ j d W
    M≤S^2/512 → B≤S/32 →
    (7/8)*S≤μ ∧ μ≤(35/32)*S ∧
    twoSidedProbability σ j d Z≤2*exp (-((j:ℝ)^10))+64*M/S^2+8*B/S := by
  intro μ M B mSmall bSmall
  have jp : 0<j := by omega
  have linearBound (a) : |R a|≤S/64+(16/S)*(R a)^2 := by
    apply (mul_le_mul_iff_left₀ S0).mp
    rw [show (S/64+(16/S)*R a^2)*S=(S^2/64+16*(R a)^2) by field_simp <;> ring]
    have square := sq_nonneg (4*|R a|-S/8)
    rw [←sq_abs (R a)]
    nlinarith only [square]
  have upper (a) : Z a≤(33/32)*S+W a+(16/S)*(R a)^2 := by
    linarith only [decomp a,(abs_le.mp (center a)).2,linearBound a,le_abs_self (R a)]
  have mu := meanMono sp jp _ _ upper
  change μ≤finiteMean σ j d (fun a => (33/32)*S+W a+(16/S)*(R a)^2) at mu
  rw [meanAdd,meanAdd,meanScale σ j d (16/S) (fun a => (R a)^2)] at mu
  have cst : finiteMean σ j d (fun _ => (33/32)*S)≤(33/32)*S := by
    rw [show (fun _ : Fin d→ℤ => (33/32)*S)=(fun _ => ((33/32)*S)*1) by funext;ring,meanScale]
    exact mul_le_of_le_one_right (by linarith only [S0]) (completionLeOne sp jp)
  have weighted := mul_le_mul_of_nonneg_left mSmall (div_nonneg (by norm_num : (0:ℝ)≤16) S0.le)
  have weightedCap : (16/S)*M≤S/32 := weighted.trans_eq (by field_simp <;> ring)
  have muUp : μ≤(35/32)*S := by linarith only [mu,cst,weightedCap,bSmall]
  have lower (a) : (31/32)*S+(-(1:ℝ))*W a+(-(16/S))*(R a)^2≤Z a := by
    linarith only [decomp a,(abs_le.mp (center a)).1,linearBound a,neg_abs_le (R a)]
  have low := meanMono sp jp _ _ lower
  change finiteMean σ j d (fun a => (31/32)*S+(-(1:ℝ))*W a+(-(16/S))*(R a)^2)≤μ at low
  rw [meanAdd,meanAdd,meanScale σ j d (-1) W,
    meanScale σ j d (-(16/S)) (fun a => (R a)^2)] at low
  have debt := exhaustionBound σ j d big sp dim
  have jb : (64:ℝ)≤j := Nat.cast_le.mpr big
  have J : (64:ℝ)≤(j:ℝ)^10 := jb.trans (le_self_pow₀ (by linarith only [jb]) (by decide))
  have ex : (64:ℝ)≤exp ((j:ℝ)^10) := by linarith only [J,add_one_le_exp ((j:ℝ)^10)]
  have tiny : 2*exp (-((j:ℝ)^10))≤1/32 := by
    rw [exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [ex])
  have completion : (31/32:ℝ)≤finiteMean σ j d (fun _ => 1) := by linarith only [debt,tiny]
  have cstLow : (31/32)*S*(31/32)≤finiteMean σ j d (fun _ => (31/32)*S) := by
    rw [show (fun _ : Fin d→ℤ => (31/32)*S)=(fun _ => ((31/32)*S)*1) by funext;ring,meanScale]
    exact mul_le_mul_of_nonneg_left completion (by linarith only [S0])
  have muLow : (7/8)*S≤μ := by linarith only [low,cstLow,weightedCap,bSmall,S0]
  have μp : 0<μ := by linarith only [muLow,S0]
  refine ⟨muLow,muUp,?_⟩
  let Fail (a : Fin d→ℤ) := μ/2 < |Z a-μ|
  let BadR (a : Fin d→ℤ) := S^2/64<(R a)^2
  let BadW (a : Fin d→ℤ) := S/8<W a
  have imp (a) (lose : Fail a) : BadR a ∨ BadW a := by
    by_contra hn
    have hR : (R a)^2≤S^2/64 := le_of_not_gt (not_or.mp hn).1
    have hW : W a≤S/8 := le_of_not_gt (not_or.mp hn).2
    have lR : |R a|≤S/8 := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      linarith only [hR,show (S/8)^2=S^2/64 by ring]
    have good : |Z a-μ|≤μ/2 := by
      rw [abs_le]
      constructor
      · linarith only [decomp a,(abs_le.mp lR).1,(abs_le.mp (center a)).1,hW,muUp,S0]
      · linarith only [decomp a,(abs_le.mp lR).2,(abs_le.mp (center a)).2,hW,muLow,S0]
    exact not_lt_of_ge good lose
  have dominate (a : Fin d→ℤ) : (if Fail a then (1:ℝ) else 0)≤
      (if BadR a then 1 else 0)+(if BadW a then 1 else 0) := by
    by_cases h : Fail a
    · rcases imp a h with hR|hW
      · rw [if_pos h,if_pos hR]; split <;> norm_num
      · rw [if_pos h,if_pos hW]; split <;> norm_num
    · rw [if_neg h]; split <;> split <;> norm_num
  have prob := meanMono sp jp _ _ dominate
  rw [meanAdd] at prob
  change completedProbability σ j d Fail≤completedProbability σ j d BadR+completedProbability σ j d BadW at prob
  have rp := markov sp jp (fun a => (R a)^2) (fun _ => sq_nonneg _)
    (show 0<S^2/64 by positivity)
  have wp := markov sp jp W nonnegative (show 0<S/8 by positivity)
  change completedProbability σ j d BadR≤M/(S^2/64) at rp
  change completedProbability σ j d BadW≤B/(S/8) at wp
  rw [twoSidedOnCompletion _ _ _ _ μp]
  change probabilityWithExhaustion σ j d Fail≤_
  rw [probabilityWithExhaustionEq]
  rw [show M/(S^2/64)=64*M/S^2 by field_simp <;> ring] at rp
  rw [show B/(S/8)=8*B/S by field_simp <;> ring] at wp
  linarith only [prob,rp,wp,debt]

private theorem sumProduct (S : Finset (ℕ×ℕ)) (f : (ℕ×ℕ)×(ℕ×ℕ)→ℝ) :
    ∑v∈S,∑w∈S,f (v,w)=∑z∈S.product S,f z :=
  (Finset.sum_product (s:=S) (t:=S) (f:=f)).symm

theorem diagonalAndPairs {d j σ : ℕ} (S : Finset (ℕ×ℕ))
    (Y R U : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) (density : (ℕ×ℕ)→ℝ)
    (A K L η : ℝ) (J : ℕ) (sp : 0<σ) (jp : 0<j)
    (K0 : 0≤K) (L0 : 0≤L) (η0 : 0≤η)
    (ds : ∀v∈S,0≤density v) (decomp : ∀v x,R v x=Y v x-U v x)
    (bounds : ∀v∈S,∀a,|R v a|≤1 ∧ 0≤Y v a ∧ 0≤U v a ∧ U v a≤L*density v)
    (near : ∀v∈S,∀w∈S,v≠w →
      finiteMean σ j d (fun a => Y v a*Y w a)≤K*(density v*density w))
    (far : ∀v∈S,∀w∈S,v≠w → 1/(J:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      finiteMean σ j d (fun a => R v a*R w a)≤η*(density v*density w))
    (weightedClose : (∑z∈(S.product S).filter (fun z =>
      z.1≠z.2 ∧ |(z.2.1:ℝ)/z.2.2-(z.1.1:ℝ)/z.1.2|<1/(J:ℝ)), density z.1*density z.2)
      ≤A*(∑v∈S,density v)^2) :
    finiteMean σ j d (fun a => (∑v∈S,R v a)^2)≤
      (S.card:ℝ)+(K+L^2)*A*(∑v∈S,density v)^2+η*(∑v∈S,density v)^2 := by
  let Close := (S.product S).filter (fun z =>
    z.1≠z.2 ∧ |(z.2.1:ℝ)/z.2.2-(z.1.1:ℝ)/z.1.2|<1/(J:ℝ))
  let P := fun (z : (ℕ×ℕ)×(ℕ×ℕ)) => density z.1*density z.2
  let G := fun (z : (ℕ×ℕ)×(ℕ×ℕ)) =>
    (if z.1=z.2 then (1:ℝ) else 0)+(if z∈Close then (K+L^2)*P z else 0)+η*P z
  have expansion : (fun a => (∑v∈S,R v a)^2)=
      (fun a => ∑z∈S.product S,R z.1 a*R z.2 a) := by
    funext a
    rw [sq,sum_mul,←sumProduct]
    apply sum_congr rfl
    intro v _
    rw [mul_sum]
  rw [expansion,meanSum]
  have main (z : (ℕ×ℕ)×(ℕ×ℕ)) (hz : z∈S.product S) :
      finiteMean σ j d (fun a => R z.1 a*R z.2 a)≤G z := by
    obtain ⟨hv,hw⟩ := mem_product.mp hz
    have p0 : 0≤P z := mul_nonneg (ds _ hv) (ds _ hw)
    by_cases same : z.1=z.2
    · have dia (a) : R z.1 a*R z.2 a≤1 := by
        rw [same,←sq,←sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (bounds _ hw a).1 2).trans_eq (one_pow _)
      have mm := (meanMono sp jp _ _ dia).trans (completionLeOne sp jp)
      apply mm.trans
      dsimp only [G]
      rw [if_pos same]
      have val : 0≤(if z∈Close then (K+L^2)*P z else 0) := by
        split
        · exact mul_nonneg (add_nonneg K0 (sq_nonneg _)) p0
        · exact le_rfl
      linarith only [mul_nonneg η0 p0,val]
    · by_cases cl : z∈Close
      · have per (a) : R z.1 a*R z.2 a≤Y z.1 a*Y z.2 a+L^2*P z := by
          obtain ⟨_,y0,u0,uc⟩ := bounds _ hv a
          obtain ⟨_,y1,u1,ud⟩ := bounds _ hw a
          rw [decomp,decomp]
          have z := mul_le_mul uc ud u1 (mul_nonneg L0 (ds _ hv))
          dsimp only [P]
          nlinarith only [z,mul_nonneg y0 u1,mul_nonneg y1 u0]
        have f := meanMono sp jp _ _ per
        rw [meanAdd] at f
        have c : finiteMean σ j d (fun _ => L^2*P z)≤L^2*P z := by
          have e : (fun _ : Fin d→ℤ => L^2*P z)=fun _ => (L^2*P z)*1 := by funext _; rw [mul_one]
          rw [e,meanScale]
          exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) p0) (completionLeOne sp jp)
        have p := near _ hv _ hw same
        change finiteMean σ j d (fun a => Y z.1 a*Y z.2 a)≤K*P z at p
        dsimp only [G]
        rw [if_neg same,if_pos cl]
        nlinarith only [f,p,c,mul_nonneg η0 p0]
      · have f : 1/(J:ℝ)≤|(z.2.1:ℝ)/z.2.2-(z.1.1:ℝ)/z.1.2| :=
          le_of_not_gt (fun hh => cl (mem_filter.mpr ⟨hz,same,hh⟩))
        simpa only [G,if_neg same,if_neg cl,zero_add,P] using far _ hv _ hw same f
  apply (sum_le_sum main).trans
  simp only [G,sum_add_distrib,←mul_sum]
  have diag : (∑z∈S.product S,if z.1=z.2 then (1:ℝ) else 0)=(S.card:ℝ) := by
    rw [←sumProduct]
    have row (v : ℕ×ℕ) (hv : v∈S) : (∑w∈S,if v=w then (1:ℝ) else 0)=1 := by
      rw [sum_eq_single v]
      · simp
      · intro w _ h; simp [Ne.symm h]
      · exact fun h => (h hv).elim
    simp only [sum_congr rfl row,sum_const,nsmul_eq_mul,mul_one]
  rw [diag]
  have inside : (∑z∈S.product S,if z∈Close then (K+L^2)*P z else 0)=
      (K+L^2)*(∑z∈Close,P z) := by
    classical
    rw [←sum_filter,mul_sum]
    congr 1
    ext z
    simp only [Close,mem_filter]
    tauto
  have pSum : (∑z∈S.product S,P z)=(∑v∈S,density v)^2 := by
    rw [←sumProduct]
    dsimp only [P]
    simp_rw [←mul_sum]
    rw [←sum_mul,←sq]
  rw [inside,pSum]
  have wb := mul_le_mul_of_nonneg_left weightedClose (add_nonneg K0 (sq_nonneg L))
  rw [←mul_assoc] at wb
  exact add_le_add_left (add_le_add_right wb _) _

end MainRoutedOwnTailCore
#print axioms MainRoutedOwnTailCore.finiteTail

#print axioms MainRoutedOwnTailCore.diagonalAndPairs
