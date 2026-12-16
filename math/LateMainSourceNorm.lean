module

public import LateInternalEndpoint
public import MainPrintedNormArguments
public import NativeLateMainFixedSite

@[expose] public section

/-! Astra 6.2. Late source coefficients and actual gate arguments fit
the existing three-input-length verified numerical dispatchers. -/
noncomputable section
namespace LateMainSourceNorm
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open NativeLateMainSchedule (sigma sourceWidth actualGuards)
open FifthOwnRationalPopulation (workScale workTop)
open FiniteGaussianCost (radius)
open FifthPrintedGateWiring (rationalArgument algebraicArgument)
open FieldIncidences (Point)
open MainRoutedSchedule (Bands)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000

def Supported (k N : ℕ) (xs : List (Option ℤ)) : Prop :=
  ∀i,(drawCoordinate xs i).natAbs≤radius (sigma k N) N.size

theorem radiusPrice {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,radius (sigma k N) N.size≤M N := by
  filter_upwards [NativeLateMainDenominator.width0 late,
    LateInternalSizeReserve.logSizeSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100)),
    MainExecutedNormHeight.scales,FifthOwnRationalPopulation.mainRanges,workTop.eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N top size scales hrange wp large
  have s0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le large)
  have σ0 : 0<(sigma k N:ℝ) := Nat.cast_pos.mpr (NativeLateMainRootTape.sigmaPos k large)
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<5).trans_le scales.1)
  have r0 : 0<(radius (sigma k N) N.size:ℝ) := by unfold radius;push_cast;positivity
  have logR : log (radius (sigma k N) N.size:ℝ)=
      2*log (NativeLateMainSchedule.width k N (topBits N):ℝ)+20*log (N.size:ℝ) := by
    unfold radius
    rw [Nat.cast_mul,Nat.cast_pow,log_mul σ0.ne' (pow_pos s0 _).ne',log_pow,LateInternalEndpoint.sigmaLog k large]
    norm_num
    ring
  have W : workScale N≤log (M N:ℝ) := hrange.2.2.2.2.1
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (log_le_log_iff r0 m0).mp
  rw [logR]
  linarith only [top,(div_lt_iff₀ wp).mp size,W,wp]

theorem height {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀{n : ℕ},n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)}
      (base : BaseFamily N n (M N) G),∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      ∀xs : List (Option ℤ),Supported k N xs → ∀i,(sampledForm Q r (base.form Q r) xs i).natAbs≤N := by
  filter_upwards [radiusPrice late,MainExecutedNormHeight.scales,FifthBaseCenter.sampledPrice] with N rcap ⟨m5,d4,dm,_⟩ root
  intro n deg G base Q hQ r hr xs support i
  let m := M N
  let d := mainDegree N
  let R := radius (sigma k N) N.size
  obtain ⟨pr,edge,qU⟩ := fieldPrimeData hQ
  have rq := (offsetLt hQ hr).le
  have lo : 3*m<4*Q := by dsimp only [m];omega
  have bt := root Q pr.pos lo
  obtain ⟨anchor,digits,binary,_,_⟩:=base.valid Q hQ r hr
  have ic := FifthBaseCenter.parityHeight (base.c Q r) (base.e Q r) (n+2) N r Q m pr.pos rq qU
    (deg ▸ bt) anchor digits binary i.val (Nat.le_of_lt_succ i.isLt)
  have ib : ((base.form Q r) i).natAbs≤(d+3)*m := by
    change |(((base.form Q r) i : ℤ):ℝ)|≤_ at ic
    dsimp only [d]
    rw [deg,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at ic
    exact_mod_cast ic
  let x := if i.val=0 then 0 else drawCoordinate xs (i.val-1)
  have u : x.natAbs≤R := by dsimp only [x];split <;> first | exact Nat.zero_le _ | exact support _
  have w := support i.val
  have dx : ((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val).natAbs≤2*(m*R) := by
    calc
      _ ≤ ((Q:ℤ)*x).natAbs+((r:ℤ)*drawCoordinate xs i.val).natAbs := Int.natAbs_sub_le _ _
      _ ≤ m*R + m*R := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul qU u) (Nat.mul_le_mul (rq.trans qU) w)
      _ = _ := by ring
  have fst := Int.natAbs_add_le ((base.form Q r) i) (2*((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val))
  rw [Int.natAbs_mul] at fst
  have a : (sampledForm Q r (base.form Q r) xs i).natAbs≤(d+3)*m+4*(m*R) :=
    fst.trans (Nat.add_le_add ib (by change 2*_≤4*(m*R);omega))
  have b := Nat.add_le_add (Nat.mul_le_mul_right m dm) (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m rcap))
  have c : (d+3)*m+4*(m*R)≤m^3 := by nlinarith only [b,Nat.mul_le_mul_right (m^2) m5]
  exact a.trans (c.trans ((Nat.pow_le_pow_right (by omega : 0<m) ((by decide : 3≤4).trans d4)).trans
    (MainExecutedNormHeight.heightPow N)))

theorem arguments {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀{n : ℕ},n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)}
      (base : BaseFamily N n (M N) G),∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      ∀xs : List (Option ℤ),Supported k N xs → ∀(i : Fin 5) (p : ℕ),
      ∀v∈FifthChildRationalPopulation.rawBox p (M N) (sourceWidth k N i) Q r ((r:ZMod p)*(Q:ZMod p)⁻¹),
       rationalArgument p Q r v≤N^3 ∧ algebraicArgument n Q r (base.form Q r) xs v≤N^3 := by
  filter_upwards [height late,actualGuards late,MainExecutedNormHeight.scales,eventually_gt_atTop (0:ℕ)]
    with N coeff guards scales pos
  intro n deg G base Q hQ r hr xs supported i p v hv
  let s:=MainRoutedSchedule.centre N i
  have band : Bands N i s := mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have fit : sourceWidth k N i≤M N := by have w := (guards i s band).widthPrime;change _≤3*M N/4 at w;omega
  obtain ⟨va,vb⟩:=MainPrintedNormArguments.rawPoint _ fit hv
  have dr : r≤M N := (offsetLt hQ hr).le.trans (fieldPrimeData hQ).2.2
  have mN : M N≤N := MainExecutedRationalGate.heightLe pos
  have dN : n+2+1≤N := by have :=scales.2.2.1;omega
  have co := coeff deg base Q hQ r hr xs supported
  refine ⟨(Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans ?_),
    MainInternalChildLoop.normHeight _ _ dN (deg ▸ MainExecutedNormHeight.heightPow N) va vb co⟩
  exact (Nat.mul_le_mul (dr.trans mN) (vb.trans mN)).trans (by rw [←pow_two];exact Nat.pow_le_pow_right pos (by decide : 2≤3))

end LateMainSourceNorm
set_option linter.hashCommand false in
#print axioms LateMainSourceNorm.arguments
