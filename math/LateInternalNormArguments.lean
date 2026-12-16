module

public import MainPrintedNormArguments
public import MainExecutedCoefficientSupport
public import NativeLateMainJointLaw
public import LateInternalProfile
public import MainInternalSharpQuota

@[expose] public section

/-! Astra 6.2. Support, coefficient heights and the polynomial bound on
reached child tapes for the actual rounded internal search. -/
noncomputable section
namespace LateInternalNormArguments
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open NativeLateMainSchedule NativeLateMainRootTape LateInternalGeometry LateInternalProfile
open MainExecutedNormHeight (heightPow)
open FiniteGaussianCost (radius points)
open MainExecutedCoefficientSupport (Allowed)
open FifthIncomingPublic
open MainParentChildIncidences (tapeForm)
open OriginalFiniteCoefficientLaw (coordinate vectors)
open FiniteExpectation OriginalFieldLaw
open OriginalFiniteCoefficientLaw (choices empty push)
open scoped Classical Topology
set_option maxHeartbeats 8500000
set_option maxRecDepth 22000

theorem scales {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,
    5≤M N ∧ 4≤mainDegree N ∧ mainDegree N+3≤M N ∧ radius (sigma k N) N.size≤(M N)^2 := by
  filter_upwards [MainExecutedNormHeight.scales,MainInternalSharpQuota.bounds,mainRanges,
    NativeLateMainDenominator.width0 late,workTop.eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2] with N ⟨m5,d4,dm,_⟩ sharp ranges width0 wp ns
  refine ⟨m5,d4,dm,?_⟩
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<5).trans_le m5)
  have S0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le ns)
  have w0 : 0<(width k N (topBits N):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have j0 : 0≤log (N.size:ℝ) := log_nonneg (Nat.one_le_cast.mpr ((by decide : 1≤2).trans ns))
  have d0 : 0≤log (mainDegree N:ℝ) := log_nonneg (Nat.one_le_cast.mpr ((by decide : 1≤4).trans d4))
  have r0 := mul_nonneg (Nat.cast_nonneg (mainDegree N) : (0:ℝ)≤_) (log_nonneg (by norm_num : (1:ℝ)≤2))
  have sharp := sharp.overhead
  have hM : workScale N≤log (M N:ℝ) := ranges.2.2.2.2.1
  have rad : radius (sigma k N) N.size=(width k N (topBits N))^2*N.size^20 := by
    unfold radius sigma
    ring
  rw [rad]
  have cast : (((width k N (topBits N))^2*N.size^20:ℕ):ℝ)≤(((M N)^2:ℕ):ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_pow]
    apply (log_le_log_iff (mul_pos (pow_pos w0 _) (pow_pos S0 _)) (pow_pos m0 _)).mp
    rw [log_mul (pow_ne_zero _ w0.ne') (pow_ne_zero _ S0.ne'),log_pow,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [width0,hM,sharp,j0,d0,r0,wp,log_nonneg (by norm_num : (1:ℝ)≤8)]
  exact_mod_cast cast

def Supported (k N : ℕ) (xs : List (Option ℤ)) := ∀i : ℕ,
    (drawCoordinate xs i).natAbs≤radius (sigma k N) N.size

theorem executionHeight {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}, n+2=mainDegree N → ∀
    {b : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),Supported k N xs →
    ∀i,(sampledForm Q r (base.form Q r) xs i).natAbs≤N := by
  filter_upwards [scales late,FifthBaseCenter.sampledPrice] with N ⟨m5,d4,dm,rho⟩ root
  intro n deg b base Q hQ r hr xs supported i
  let m := M N
  let d := mainDegree N
  let R := radius (sigma k N) N.size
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
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at ic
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

/-- The coefficient support is the literal output support of the
truncated finite native sampler. -/
theorem vectorSupport {σ j : ℕ} (sp : 0<σ) (jp : 0<j) (d : ℕ)
    (xs : List (Option ℤ)) (hx : xs∈(vectors σ j sp jp d).support) :
    xs.length=d ∧ ∀z∈xs,Allowed (radius σ j) z := by
  induction d generalizing xs with
  | zero =>
    have nil : xs=[] := by simpa only [vectors,empty,mem_singleton] using hx
    subst xs
    simp
  | succ d ih =>
    simp only [vectors,push,mem_image] at hx
    obtain ⟨⟨a,as⟩,hw,rfl⟩ := hx
    have x := mem_sigma.mp hw
    have ha : a∈choices σ j := x.1
    have tail := ih as x.2
    refine ⟨by simp [tail.1],fun z hz=>?_⟩
    rcases List.mem_cons.mp hz with h|h
    · subst z
      cases a with
      | none => trivial
      | some a =>
        have qa : a∈FiniteGaussianCost.points σ j := by simpa [choices] using ha
        have ⟨l,r⟩:=mem_Icc.mp qa
        change a.natAbs≤radius σ j
        omega
    · exact tail.2 z h

theorem ofReads {k N : ℕ} (xs : List (Option ℤ))
    (bound : ∀z∈xs,Allowed (radius (sigma k N) N.size) z) : Supported k N xs := by
  intro i
  unfold drawCoordinate
  cases e : xs[i]? with
  | none => simp
  | some z =>
    have b := bound z (List.mem_of_getElem? e)
    cases z with
    | none => simp
    | some a => exact b

theorem actualSupport {k N M d : ℕ} (large : 64≤N.size) (env : 0<envSize M)
    (z : NativeLateMainJointLaw.Tape) (hz : z∈(NativeLateMainJointLaw.law k N M d large env).support) :
    z.2.length=d ∧ Supported k N z.2 := by
  have q : z.2∈(vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) d).support :=
    (mem_sigma.mp hz).2
  have h:=vectorSupport _ _ _ _ q
  exact ⟨h.1,ofReads z.2 h.2⟩

theorem decoded {k N : ℕ} (d : ℕ) {xs : List (Option ℤ)} (good : Supported k N xs) :
    Supported k N (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)) := by
  intro i
  by_cases h : i<d
  · have coord := FifthSourceIdealPair.listCoordinate (PhysicalFiniteSampler.decode d xs) (⟨i,h⟩ : Fin d)
    rw [show i=(⟨i,h⟩ : Fin d).val from rfl,coord]
    exact good i
  · simp [drawCoordinate,VectorCoefficientLaw.listed,List.getElem?_ofFn,h]

theorem internal {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀{n : ℕ},n+2=mainDegree N →
    ∀{B₂ : Polynomial (ZMod 2)} (A : BaseFamily N n (M N) B₂),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs,Supported k N xs →
    ∀e,eligible k N e → ∀(p : ℕ) (s : ZMod p),
    ∀v∈FifthChildRationalPopulation.rawBox p (M N) (width k N e) Q r s,
      FieldIncidences.norm (tapeForm Q r (A.form Q r) xs) v/p≤N^3 := by
  filter_upwards [executionHeight late,scales late,LateInternalProfile.actual late,eventually_gt_atTop (0:ℕ)]
    with N coeff h geo pos
  intro n dn B₂ A Q hQ r hr xs read e ok p s v hv
  have w : width k N e≤M N := ((geo e ok).2.2.2.2.2.2.2).trans (by omega)
  have coord := MainPrintedNormArguments.rawPoint s w hv
  have Mle := MainExecutedRationalGate.heightLe pos
  have d : n+2+1≤N := by omega
  refine (Nat.div_le_self _ _).trans (MainInternalChildLoop.normHeight _ _ d
    (dn ▸ heightPow N) coord.1 coord.2 ?_)
  exact coeff dn A Q hQ r hr _ (decoded (n+2) read)

end LateInternalNormArguments
