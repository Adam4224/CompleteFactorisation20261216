module

public import RoundedScoreCutoffs

@[expose] public section

/-! Astra 6.2. Both Rankin-tail prices at the literal floor and ceiling
cutoffs in the signed estimate. A single lower bound on the physical
mesh pays the endpoint term at each score. -/
noncomputable section
namespace ScoreCutoffBudget
open Real ScaleUnitSieve RoundedScoreCutoffs

theorem prices {L H a ρ G : ℝ} {h len : ℕ} (hp : 0<h) (lp : 0<len) (L8 : 8≤L)
    (az : 0≤a) (aL : a≤L^5/4) (Hz : L^16≤H) (ρz : 0≤ρ) (ρL : 2*ρ+20≤L)
    (Gz : 0≤G) (boundG : G≤L^6) (tiltC : SmoothEuler.tiltConstant 1≤L/4)
    (mesh : H*L^8≤log ((len:ℝ)/h)) :
    let z := up a
    let v := down (L^16)
    let U := up (highLog ρ H a z)
    0<z ∧ 0<v ∧ 0<U ∧ 1/(z:ℝ)≤exp (-a) ∧ (h:ℝ)/len≤exp (-a) ∧
    ∀s : ℕ,∀r : ℝ,(s=v ∧ r=a+2*G) ∨ (s=U ∧ r=a+2*(ρ*H)) →
      r+log 4+SmoothEuler.tiltConstant 1*log (1+1/tau z)≤tau z*log s ∧
      (s:ℝ)*z*((h:ℝ)/len)≤exp (-r)/4 := by
  intro z v U
  let Q := log (2*(z:ℝ))
  let F := highLog ρ H a z
  have L1 : 1≤L := by linarith only [L8]
  have L0 := zero_le_one.trans L1
  have p1 (i : ℕ) := one_le_pow₀ (n := i) L1
  have cmp {i j : ℕ} (ij : i≤j) := pow_le_pow_right₀ L1 ij
  have four := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have two := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  obtain ⟨zp,_zlo,zhi⟩ := ceilLog az
  have z1 : (1:ℝ)≤z := by exact_mod_cast zp
  have zpos := zero_lt_one.trans_le z1
  have Qeq : Q=log 2+log (z:ℝ) := log_mul (by norm_num) zpos.ne'
  have Qp : 0<Q := log_pos (by nlinarith only [z1] : 1<2*(z:ℝ))
  have l5 : L≤L^5 := le_self_pow₀ L1 (by decide)
  have qB : Q≤L^5 := by linarith only [Qeq,zhi,aL,two,l5,L8]
  have logz : log (z:ℝ)≤L^5 := by linarith only [qB,Qeq,log_nonneg (by norm_num : (1:ℝ)≤2)]
  have log1 := log_le_sub_one_of_pos (by linarith only [Qp] : 0<1+Q)
  have oh : overhead z≤L^6 := by
    change log 4+SmoothEuler.tiltConstant 1*log (1+1/tau z)≤L^6
    rw [show 1/tau z=Q by dsimp only [tau,Q];simp]
    have prod := mul_le_mul tiltC (show log (1+Q)≤L^5 by linarith only [qB,log1])
      (log_nonneg (by linarith only [Qp])) (by linarith only [L0] : 0≤L/4)
    have mul : L/4*L^5=L^6/4 := by ring
    have l6 : L≤L^6 := le_self_pow₀ L1 (by decide)
    linarith only [four,prod,mul,l6,L8]
  have l56 : L^5≤L^6 := cmp (by decide)
  have lh : L^6≤H := (cmp (by decide : 6≤16)).trans Hz
  have H1 := (p1 6).trans lh
  have H0 := zero_le_one.trans H1
  have al : a≤L^5 := by linarith only [aL,p1 5]
  have aH := al.trans (l56.trans lh)
  have small : (a+2*G+overhead z)*Q≤L^16-log 2 := by
    have m := mul_le_mul (by linarith only [al,boundG,oh,l56] : a+2*G+overhead z≤4*L^6) qB Qp.le (by positivity)
    have gap := mul_le_mul_of_nonneg_right L8 (pow_nonneg L0 11)
    have id : L*L^11=L^12 := by ring
    have id' : 4*L^6*L^5=4*L^11 := by ring
    have l16 : L^12≤L^16 := cmp (by decide)
    linarith only [m,gap,id,id',two,l16,p1 11]
  have large : a+overhead z≤20*H := by linarith only [aH,oh,lh,H0]
  have full : F≤2*(H*L^6) := by
    have bnd := mul_le_mul ρL (by linarith only [aH,H0] : H+a/8≤2*H)
      (by linarith only [az,H0] : 0≤H+a/8) L0
    have tot := mul_le_mul bnd qB Qp.le (mul_nonneg L0 (by linarith only [H0]))
    exact tot.trans_eq (by ring)
  have mid : max (2*G) (2*(ρ*H))≤L*H := by
    apply max_le
    · have t := mul_le_mul_of_nonneg_right L8 H0;linarith only [t,boundG,lh,H0]
    · have t := mul_le_mul_of_nonneg_right ρL H0;nlinarith only [t,H0]
  have H6 := (mul_one H).symm.le.trans (mul_le_mul_of_nonneg_left (p1 6) H0)
  have big : max (L^16) (F+log 2)≤3*(H*L^6) := max_le (by linarith only [Hz,H6,H1]) (by linarith only [full,two,H6,H1])
  have log2L : log 2≤L^16 := by linarith only [two,p1 16]
  apply actual hp lp az H0 ρz Gz log2L small large
  apply le_trans _ mesh
  have xx : L*H≤H*L^6 := (mul_comm L H).le.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ L1 (by decide : 6≠0)) H0)
  have gap := mul_le_mul_of_nonneg_right L8 (pow_nonneg L0 6)
  have LL : (7:ℝ)*L^6≤L^8 := by
    have id : L*L^6=L^7 := by ring
    linarith only [gap,id,cmp (by decide : 7≤8),pow_nonneg L0 6]
  have go := mul_le_mul_of_nonneg_left LL H0
  nlinarith only [four,mid,big,go,H6,H1,L8,xx,aH,logz,l56,lh,Hz,p1 16,
    show 3≤H from (by linarith only [L8,l5,l56,lh])]

end ScoreCutoffBudget
#print axioms ScoreCutoffBudget.prices
