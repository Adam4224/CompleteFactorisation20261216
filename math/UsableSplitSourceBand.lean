module

public import MainTopRecursiveSupply
public import PrivateSplitWindow

@[expose] public section

/-! Astra 6.2. A positive supply of unramified split tags survives both
field-dependent deletion and numerical recognition exceptions in the same band. -/
noncomputable section
namespace UsableSplitSourceBand
open Filter Real Finset FifthIncoming FifthWindowCase FifthOwnRationalPopulation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def usable (m a : ℕ) (bad : ℕ→Prop) := (sourcePrimes a).filter (fun p =>
  PrivateSplitSupply.accepts m p ∧ ¬bad p ∧ ¬NumericalPrimeBands.bad p)

private theorem estimates (rh : RiemannHypothesis) : ∀ᶠ a : ℕ in atTop,
    let T := sourcePrimes a
    let L := log (2*(a:ℝ))
    0<L ∧ (T.card:ℝ)*L≤(81/64:ℝ)*a ∧
      ((T.filter NumericalPrimeBands.bad).card:ℝ)*L≤(a:ℝ)/32 := by
  have nt : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have twice : Tendsto (fun n : ℕ=>2*n) atTop atTop := tendsto_atTop.mpr
    (fun k=>(eventually_ge_atTop k).mono (fun n hn=>by omega))
  filter_upwards [twice.eventually primePriceSmall,nt.eventually (TiltedLimits.powers 64 (3/4) 1 (by norm_num)),
    (Real.tendsto_log_atTop.comp nt).eventually (NumericalPrimeBands.octave rh),
    nt.eventually (TiltedLimits.logBudget (64*65536) (by norm_num : (0:ℝ)<1/4)),
    (Real.tendsto_log_atTop.comp nt).eventually_ge_atTop 8,eventually_ge_atTop (2:ℕ)]
    with a err small num logs lg large
  intro T L
  simp only [Function.comp_apply] at lg num
  have ap : 0<(a:ℝ) := Nat.cast_pos.mpr (by omega)
  have la : 0≤log (a:ℝ) := by linarith only [lg]
  have lp : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have leq : L=log 2+log (a:ℝ) := log_mul (by norm_num) ap.ne'
  have lratio : L≤(9/8)*log (a:ℝ) := by linarith only [leq,lp,lg]
  have lpos : 0<L := by linarith only [leq,lg,log_nonneg (by norm_num : (1:ℝ)≤2)]
  have er : primePrice (2*a)≤2*(a:ℝ)^(3/4:ℝ) := by
    push_cast at err
    rw [mul_rpow (by norm_num : (0:ℝ)≤2) ap.le] at err
    have z : (2:ℝ)^(3/4:ℝ)≤2 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (3/4:ℝ)≤1)).trans_eq (rpow_one 2)
    exact err.trans (mul_le_mul_of_nonneg_right z (rpow_nonneg ap.le _))
  rw [rpow_one] at small
  have th := (abs_le.mp (thetaBand rh (a:=a) (b:=2*a) (B:=2*a) (by omega) (by omega) le_rfl)).2
  push_cast at th
  have thetaMax : theta T≤(9/8:ℝ)*a := by
    change theta T-(_-_)≤_ at th
    linarith only [th,er,small]
  have tmin : (T.card:ℝ)*log (a:ℝ)≤theta T := by
    have z := sum_le_sum (s:=T) (fun p hp=>log_le_log ap
      (Nat.cast_le.mpr ((sourcePrimeData hp).2.1.le)))
    simpa only [theta,sum_const,nsmul_eq_mul] using z
  have cap := mul_le_mul_of_nonneg_left lratio (Nat.cast_nonneg T.card : (0:ℝ)≤T.card)
  have ns := num T (fun p hp=>by
    rw [exp_log ap]
    exact ⟨Nat.cast_le.mpr (sourcePrimeData hp).2.1.le,by exact_mod_cast (sourcePrimeData hp).2.2⟩)
  change ((T.filter NumericalPrimeBands.bad).card:ℝ)≤65536*exp (3*log (a:ℝ)/4) at ns
  have ex : exp (3*log (a:ℝ)/4)=(a:ℝ)^(3/4:ℝ) := by rw [rpow_def_of_pos ap];congr 1;ring
  rw [ex] at ns
  have eps : 32*65536*L≤(a:ℝ)^(1/4:ℝ) := by linarith only [logs,lratio,la]
  have nprice := mul_le_mul ns eps (by linarith only [lpos] : (0:ℝ)≤32*65536*L)
    (mul_nonneg (by norm_num) (rpow_nonneg ap.le (3/4:ℝ)))
  have id : 65536*(a:ℝ)^(3/4:ℝ)*(a:ℝ)^(1/4:ℝ)=65536*a := by
    rw [mul_assoc,←rpow_add ap];norm_num
  rw [id] at nprice
  exact ⟨lpos,by linarith only [cap,tmin,thetaMax],by linarith only [nprice]⟩

theorem positiveSupply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ a : ℕ in atTop,∀(m : ℕ) [NeZero m],Odd m → log (4*m:ℕ)≤(a:ℝ)^(1/10:ℝ) →
    ∀bad : ℕ→Prop,(((sourcePrimes a).filter bad).card:ℝ)≤((sourcePrimes a).card:ℝ)/4 →
    (a:ℝ)/(16*log (2*(a:ℝ)))≤(usable m a bad).card := by
  filter_upwards [estimates rh,PrivateSplitWindow.dyadic rh grh (by norm_num : (0:ℝ)<1/8)] with a est sep
  intro m inst odd modsize bad few
  let T := sourcePrimes a
  let S := PrivateSplitSupply.primesIn m a (2*a)
  let A := T.filter bad
  let X := T.filter NumericalPrimeBands.bad
  let G := usable m a bad
  let L := log (2*(a:ℝ))
  obtain ⟨lp,cap,num⟩ := est
  have sp := (abs_le.mp (sep m odd modsize)).1
  have up : PrivateSplitSupply.logMass S≤(S.card:ℝ)*L := by
    have z := sum_le_sum (s:=S) (fun p hp=>log_le_log (Nat.cast_pos.mpr
      (sourcePrimeData (mem_filter.mp hp).1).1.pos) (show (p:ℝ)≤2*(a:ℝ) by
        exact_mod_cast (sourcePrimeData (mem_filter.mp hp).1).2.2))
    simpa only [PrivateSplitSupply.logMass,L,sum_const,nsmul_eq_mul] using z
  have cover : S⊆G∪(A∪X) := by
    intro p hp
    obtain ⟨ht,split⟩ := mem_filter.mp hp
    by_cases fail : bad p
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ht,fail⟩))
    by_cases exc : NumericalPrimeBands.bad p
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ht,exc⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨ht,split,fail,exc⟩)
  have card : S.card≤G.card+(A.card+X.card) :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have sums := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card : (S.card:ℝ)≤(G.card+(A.card+X.card):ℕ)) lp.le
  have f := mul_le_mul_of_nonneg_right few lp.le
  push_cast at sums
  change (A.card:ℝ)*L≤_ at f
  change ((T.card:ℝ)*L)≤_ at cap
  change (X.card:ℝ)*L≤_ at num
  change -((1/8:ℝ)*a)≤2*PrivateSplitSupply.logMass S-a at sp
  apply (div_le_iff₀ (mul_pos (by norm_num) lp)).mpr
  change (a:ℝ)≤(G.card:ℝ)*(16*L)
  linarith only [sp,up,sums,f,cap,num]
end UsableSplitSourceBand
#print axioms UsableSplitSourceBand.positiveSupply
