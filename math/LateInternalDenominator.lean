module

public import LateInternalAnchors
public import NativeMainIncomingDenominator

@[expose] public section

/-! Astra 6.2. The scalar density shift holds at fixed denominator
through every internal level, including the clamped child cutoff. -/
noncomputable section
namespace LateInternalDenominator

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule LateInternalGeometry LateInternalEndpoint
open LateInternalAnchors (dividedAnchors)
open NativeLateMainDenominator (outer)
open OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open AuxiliaryOuterReferences (Site)
open FifthOwnRationalPopulation (rootScale workScale fieldHeight rationalCutoff)
open FifthHighBoxes (E)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 19000

def refSite {M V : ℕ} (v : Site M V) : Site M V :=
  ⟨M*V,v.b,0,v.pos.trans_le v.high,
    (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (1:ℝ)≤8)).trans_eq
      (Nat.cast_mul _ _).symm,
    le_rfl,v.left,v.right,le_rfl,zero_le_one⟩

def edge (k N e q b : ℕ) : ℝ :=
  outer k N q (M N*width k N e) b 0

private theorem rowZero {n : ℕ} (np : 0<n) : ‖EvaluationPlane.row n 0‖=1 := by
  have e : EvaluationPlane.row n 0=EuclideanSpace.single ⟨0,np⟩ (1:ℝ) := by
    ext i
    by_cases h : i=⟨0,np⟩
    · subst i
      simp [EvaluationPlane.row_apply]
    have iz : i.val≠0 := fun j=>h (Fin.ext j)
    have ii : (⟨0,np⟩:Fin n)≠i := Ne.symm h
    simp [EvaluationPlane.row_apply,zero_pow iz,h,ii]
  rw [e,PiLp.norm_single,norm_one]

theorem axisCompare {k N e q : ℕ} (np : 0<mainDegree N)
    (v : Site (M N) (width k N e)) :
    let X := outer k N q v.h v.b v.t
    let E := edge k N e q v.b
    X≤(mainDegree N:ℝ)*E ∧ E≤8*X := by
  let n := mainDegree N
  let m := M N
  let V := width k N e
  let C := 8*(N.size:ℝ)^11*(sigma k N:ℝ)*(v.b:ℝ)^(n-1)/(q:ℝ)
  have C0 : 0≤C := by dsimp only [C]; positivity
  have hp : (v.h:ℝ)≤(m:ℝ)*V := by exact_mod_cast v.high
  have hi : (m:ℝ)*V≤8*(v.h:ℝ) := by linarith only [v.low]
  have lo := FifthHighEndpoint.rowLower np v.t
  have up := FifthHighEndpoint.rowUpper np v.t0 v.t1
  have ex : edge k N e q v.b=C*((m:ℝ)*V) := by
    dsimp only [edge,outer,C,n,m,V]
    rw [rowZero np,Nat.cast_mul,mul_one]
    ring
  have ax : outer k N q v.h v.b v.t = C*((v.h:ℝ)*‖EvaluationPlane.row n v.t‖) := by
    dsimp only [outer,C,n]
    ring
  dsimp only
  rw [ax,ex]
  constructor
  · have first := mul_le_mul hp up (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc
      _ ≤ C*(((m:ℝ)*V)*(n:ℝ)) := mul_le_mul_of_nonneg_left first C0
      _ = _ := by ring
  · have a := le_mul_of_one_le_right (Nat.cast_nonneg v.h : (0:ℝ)≤_) lo
    have b := hi.trans (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤8))
    calc
      _ ≤ C*(8*((v.h:ℝ)*‖EvaluationPlane.row n v.t‖)) := mul_le_mul_of_nonneg_left b C0
      _ = _ := by ring

private theorem densityPos {e z p : ℕ} (pp : 0<p) (pz : p≤z) : 0<dens e z p :=
  div_pos (SmoothRatios.positive (y:=2^e) ((one_le_div (Nat.cast_pos.mpr pp)).mpr (Nat.cast_le.mpr pz)))
    (div_pos (Nat.cast_pos.mpr (pp.trans_le pz)) (Nat.cast_pos.mpr pp))

private theorem floorFactor {X E C : ℝ} (x0 : 0<⌊X⌋₊) (e0 : 0<⌊E⌋₊)
    (c0 : 0≤C) (h : X≤C*E) : (⌊X⌋₊:ℝ)≤(2*C)*(⌊E⌋₊:ℝ) := by
  have ep : (1:ℝ)≤⌊E⌋₊ := Nat.one_le_cast.mpr e0
  have X0 : 0≤X := (Nat.cast_nonneg ⌊X⌋₊).trans (Nat.floor_le (by
    by_contra! no
    have z := Nat.floor_of_nonpos no.le
    exact x0.ne' z))
  have out : E≤2*(⌊E⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one E,ep]
  exact ((Nat.floor_le X0).trans h).trans ((mul_le_mul_of_nonneg_left out c0).trans_eq (by ring))

theorem sharpParent {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(e q p : ℕ) (v : Site (M N) (width k N e)),
      lower k N≤e → e≤upper k N → cut k N e≤e →
      0<q → q≤2^e → 0<p → p≤2^e →
      let f := cut k N e
      let X := ⌊outer k N q v.h v.b v.t⌋₊
      let E := ⌊edge k N e q v.b⌋₊
      |dens f X p-dens f E p|≤(2*OriginalScalarScoreTypical.delta N)*dens f E p := by
  filter_upwards [OriginalScalarShiftTypical.shifted rh,dividedAnchors late rh 0 (by norm_num),
    cutBounds late,MainInternalPhysicalScale.bounds,IntegerInputScales.schedule 2,geometry]
    with N shift anchors cuts par sch geo
  intro e q p v elo ehi step qp qc pp pc f X E
  have np : 0<mainDegree N := Nat.cast_pos.mp ((mul_pos (by norm_num : (0:ℝ)<8299/10000)
    (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _)).trans_le par.degreeLow)
  let v' := refSite v
  have info (u : Site (M N) (width k N e)) := by
    let z := outer k N q u.h u.b u.t
    have z0 : 0≤z := by dsimp only [z,outer];positivity
    exact anchors e q u.h u.b p u.t z elo ehi step qp qc u.pos u.high
      u.left u.right u.t0 u.t1 pp pc (by rw [rpow_zero,mul_one];exact div_le_self z0 (by norm_num)) le_rfl
  have hX := info v
  have hE := info v'
  have edgeId : outer k N q v'.h v'.b v'.t=edge k N e q v.b := rfl
  rw [edgeId] at hE
  change 0<X ∧ p≤X ∧ rootScale N≤10*index f X p ∧ index f X p≤_ ∧ _ at hX
  change 0<E ∧ p≤E ∧ rootScale N≤10*index f E p ∧ index f E p≤_ ∧ _ at hE
  have a0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have Ix : index f X p≤3*rootScale N := by linarith only [hX.2.2.2.1,a0]
  have Ie : index f E p≤3*rootScale N := by linarith only [hE.2.2.2.1,a0]
  have dpX := densityPos (e:=f) pp hX.2.1
  have dpE := densityPos (e:=f) pp hE.2.1
  have ax := axisCompare (q:=q) np v
  have ax₁ := floorFactor hX.1 hE.1 (Nat.cast_nonneg (mainDegree N)) ax.1
  have ax₂ := floorFactor hE.1 hX.1 (by norm_num : (0:ℝ)≤8) ax.2
  change (X:ℝ)≤(2*(mainDegree N:ℝ))*(E:ℝ) at ax₁
  change (E:ℝ)≤(2*(8:ℝ))*(X:ℝ) at ax₂
  have a0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have cc := cuts e step ehi
  have el : levelY f=FifthHighBoxes.E f := by simp [levelY,FifthHighBoxes.E,log_pow]
  have H0 : 0≤H N := mul_nonneg a0 (zero_le_one.trans geo.2.1)
  have W0 : 0≤workScale N := mul_nonneg a0 H0
  have capH : H N≤20*levelY f := by rw [el];linarith only [cc.1,H0]
  have capW : levelY f≤20*workScale N := by rw [el];linarith only [cc.2.1,W0]
  have root_le : rootScale N≤D N := by
    change (D N)^(1/3:ℝ)≤D N
    nth_rw 2 [←rpow_one (D N)]
    exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
  have dLe : (mainDegree N:ℝ)≤2048*D N :=
    par.degreeHigh.trans (mul_le_mul (by norm_num) root_le a0 (by norm_num))
  have L1 : 1≤L N := by linarith only [sch.2.1]
  have Lbig : log (4096*D N)≤(L N)^16 := by
    have d0 := zero_lt_one.trans_le geo.1
    have dg : log 4096≤13 := by
      rw [show (4096:ℝ)=2^12 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have Dlog : log (D N)≤L N := by
      exact log_le_log d0 (by change D N≤2*D N;linarith only [d0])
    have pow : (L N)^2≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
    rw [log_mul (by norm_num) d0.ne']
    nlinarith only [dg,Dlog,sch.2.1,pow,sq_nonneg (L N-1)]
  have cap (A B : ℕ) (An : 0<A) (Bn : 0<B)
      (ratio : (A:ℝ)≤(4096*D N)*(B:ℝ)) :
      log ((A:ℝ)/B)≤(L N)^16 :=
    (log_le_log (div_pos (Nat.cast_pos.mpr An) (Nat.cast_pos.mpr Bn))
      ((div_le_iff₀ (Nat.cast_pos.mpr Bn)).mpr ratio)).trans Lbig
  have capX := cap X E hX.1 hE.1
    (ax₁.trans (mul_le_mul_of_nonneg_right (by linarith only [dLe]) (Nat.cast_nonneg E)))
  have capE := cap E X hE.1 hX.1
    (ax₂.trans (mul_le_mul_of_nonneg_right (by linarith only [geo.1]) (Nat.cast_nonneg X)))
  let δ := OriginalScalarScoreTypical.delta N
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num)
  have δh : δ≤1/2 := (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    ((rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)).trans (by norm_num))
  rcases le_total X E with xe|ex
  · have law := shift f E X p hX.1 xe pp
      (hE.2.2.1.trans (by linarith only [hE.2.2.1,a0])) (by linarith only [Ie,a0]) capH capW capE dpX dpE
    exact law.trans (mul_le_mul_of_nonneg_right (by linarith only [δ0]) dpE.le)
  · have law := shift f X E p hE.1 ex pp
      (hX.2.2.1.trans (by linarith only [hX.2.2.1,a0])) (by linarith only [Ix,a0]) capH capW capX dpE dpX
    have Lb := neg_le_of_abs_le law
    rw [abs_sub_comm] at law
    have h : dens f X p≤2*dens f E p := by
      have z := mul_le_mul_of_nonneg_right δh dpX.le
      change -(δ*dens f X p)≤dens f E p-dens f X p at Lb
      linarith only [Lb,z]
    exact law.trans ((mul_le_mul_of_nonneg_left h δ0).trans_eq (by ring))


end LateInternalDenominator
#print axioms LateInternalDenominator.sharpParent
