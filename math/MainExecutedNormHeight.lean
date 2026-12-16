module

public import MainExecutedGateJoin
public import MainInternalChildWork
public import FifthIncomingPooledBudget
public import DyadicSearchTape

@[expose] public section

/-! Astra 6.2. Pointwise height of every polynomial and norm on the
actual coefficient support of the main field. -/
noncomputable section
namespace MainExecutedNormHeight
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainParentChildIncidences (tapeForm)
open FieldIncidences (Point)
open FiniteGaussianCost (radius)
open scoped Classical Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

theorem heightPow (N : ℕ) : (M N)^(mainDegree N)≤N := by
  have d3 : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
  have d : (mainDegree N:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have rt := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/(mainDegree N:ℝ)))
  change ((M N):ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ)) at rt
  have hi := pow_le_pow_left₀ (Nat.cast_nonneg (M N) : (0:ℝ)≤M N) rt (mainDegree N)
  rw [←Real.rpow_natCast ((N:ℝ)^_),←Real.rpow_mul (Nat.cast_nonneg N),one_div_mul_cancel d,rpow_one] at hi
  exact_mod_cast hi

theorem scales : ∀ᶠ N : ℕ in atTop,
    5≤M N ∧ 4≤mainDegree N ∧ mainDegree N+3≤M N ∧
    radius (ShortScorePhysicalWidth.sigma N) N.size≤(M N)^2 := by
  filter_upwards [MainInternalPhysicalScale.bounds,mainRanges,scaleTop.eventually_ge_atTop 100,
    workTop.eventually_ge_atTop 1,InputDegreeScale.sizeTop.eventually_ge_atTop 2,
    FifthIncomingPooledBudget.parentVolume] with N h ran large Wp sz Vcap
  have d4 : 4≤mainDegree N := by exact_mod_cast (show (4:ℝ)≤mainDegree N by linarith only [h.degreeLow,large])
  have ns : (1:ℝ)≤N.size := by exact_mod_cast (show 1≤N.size by omega)
  have logS := log_nonneg ns
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have dlog := mul_nonneg (Nat.cast_nonneg (mainDegree N) : (0:ℝ)≤mainDegree N) l2.le
  have mp : 0<(M N:ℝ) := by
    by_contra! bad
    have z := le_antisymm bad (Nat.cast_nonneg _)
    have h' : workScale N≤log (M N:ℝ) := ran.2.2.2.2.1
    rw [z,log_zero] at h'
    linarith
  have mlog : workScale N≤log (M N:ℝ) := ran.2.2.2.2.1
  have bound : 8*(N.size:ℝ)^20*(mainDegree N:ℝ)≤M N := by
    apply (log_le_log_iff (by positivity) mp).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [h.overhead,mlog,Wp,logS,dlog]
  have ints : 8*N.size^20*mainDegree N≤M N := by exact_mod_cast bound
  have s1 : 1≤N.size^20 := Nat.one_le_pow _ _ (by omega)
  have sM : N.size^20≤M N := (Nat.le_mul_of_pos_right _ (by omega : 0<mainDegree N)).trans
    ((Nat.mul_le_mul_right (mainDegree N) (by omega : N.size^20≤8*N.size^20)).trans ints)
  have ed : 8*mainDegree N≤M N := (Nat.mul_le_mul_right _ (by omega : 8≤8*N.size^20)).trans ints
  have rad : radius (ShortScorePhysicalWidth.sigma N) N.size=(parentV N)^2*N.size^20 := by
    unfold radius ShortScorePhysicalWidth.sigma
    ring
  exact ⟨by omega,d4,by omega,rad ▸ (by simpa only [pow_two] using Nat.mul_le_mul Vcap.1 sM)⟩

def Supported (N : ℕ) (xs : List (Option ℤ)) := ∀i : ℕ,
    (drawCoordinate xs i).natAbs≤radius (ShortScorePhysicalWidth.sigma N) N.size

theorem executionHeight : ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}, n+2=mainDegree N → ∀
    {b : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),Supported N xs →
    ∀i,(sampledForm Q r (base.form Q r) xs i).natAbs≤N := by
  filter_upwards [scales,FifthBaseCenter.sampledPrice] with N ⟨m5,d4,dm,rho⟩ root
  intro n deg b base Q hQ r hr xs supported i
  let m := M N
  let d := mainDegree N
  let R := radius (ShortScorePhysicalWidth.sigma N) N.size
  obtain ⟨pr,edge,upper⟩ := fieldPrimeData hQ
  have rq := (offsetLt hQ hr).le
  have lo : 3*m<4*Q := by dsimp only [m];omega
  have price := root Q pr.pos lo
  obtain ⟨anchor,center,eb,_,_⟩ := base.valid Q hQ r hr
  have ic := FifthBaseCenter.parityHeight (base.c Q r) (base.e Q r) (n+2) N r Q m pr.pos rq upper
    (deg ▸ price) anchor center eb i.val (Nat.le_of_lt_succ i.isLt)
  have ib : ((base.form Q r) i).natAbs≤(d+3)*m := by
    change |(((base.form Q r) i : ℤ):ℝ)|≤_ at ic
    dsimp only [d]
    rw [←deg]
    rw [←Int.cast_abs,←Nat.cast_natAbs] at ic
    exact_mod_cast ic
  let x := if i.val=0 then 0 else drawCoordinate xs (i.val-1)
  have ux : x.natAbs≤R := by dsimp only [x];split <;> first | exact Nat.zero_le _ | exact supported _
  have uy := supported i.val
  have dx : ((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val).natAbs≤2*(m*R) := by
    calc
      _ ≤ ((Q:ℤ)*x).natAbs+((r:ℤ)*drawCoordinate xs i.val).natAbs := Int.natAbs_sub_le _ _
      _ ≤ m*R + m*R := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul upper ux) (Nat.mul_le_mul (rq.trans upper) uy)
      _ = _ := by ring
  have first := Int.natAbs_add_le ((base.form Q r) i) (2*((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val))
  rw [Int.natAbs_mul] at first
  have h : (sampledForm Q r (base.form Q r) xs i).natAbs≤(d+3)*m+4*(m*R) := by
    apply first.trans
    exact Nat.add_le_add ib (by change 2*_≤4*(m*R);omega)
  have upperPow : (d+3)*m+4*(m*R)≤m^4 := by
    have term := Nat.mul_le_mul_left m rho
    have sm := Nat.mul_le_mul_right m dm
    change m*R≤m*m^2 at term
    change (d+3)*m≤m*m at sm
    have m3 := Nat.pow_le_pow_right (by omega : 0<m) (by decide : 2≤3)
    have cap := Nat.mul_le_mul_right (m^3) m5
    change 5*m^3≤m*m^3 at cap
    nlinarith only [term,sm,m3,cap]
  exact h.trans (upperPow.trans ((Nat.pow_le_pow_right (by omega : 0<m) d4).trans (heightPow N)))

end MainExecutedNormHeight
#print axioms MainExecutedNormHeight.executionHeight
