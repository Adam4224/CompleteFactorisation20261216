module

public import LateAuxiliaryWindow
public import AuxiliaryDenominatorDensity

@[expose] public section

/-! Astra 6.2. Near equality at a fixed denominator and bounded variation
between denominators, using the true late degrees and common clamp. -/
noncomputable section
namespace LateAuxiliaryOuterComparison
open Filter Real Finset IntegerInputScales ActualFieldDegree FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open AuxiliaryOuterReferences (Site)
open OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open FifthOwnRationalPopulation (rootScale scaleTop workScale)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 2300000
set_option maxRecDepth 17000

def edge (j : ℕ) (r : Row) (N q b : ℕ) : ℝ :=
  outer (du j) N q (fieldHeight j N*widthAt j r N) b 0

def floorRadius {j : ℕ} {r : Row} {N : ℕ} (q : ℕ) (v : BoxSite j r N) :=
  ⌊radius q v⌋₊

def denominator (j : ℕ) (r : Row) (N q b : ℕ) (o : Request (exponent j r N)) : ℝ :=
  ref o ⌊edge j r N q b⌋₊ 1

def refAt {j : ℕ} {r : Row} {N : ℕ} (v : BoxSite j r N) : BoxSite j r N :=
  AuxiliaryDenominatorDensity.refSite (M:=fieldHeight j N) (V:=widthAt j r N) v

theorem edgeSite {j : ℕ} {r : Row} {N q : ℕ} (v : BoxSite j r N) :
    floorRadius q (refAt (j:=j) (r:=r) (N:=N) v)=⌊edge j r N q v.b⌋₊ := rfl

theorem boundedParent (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j)
    {r : Row} (mem : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(q p p' : ℕ) (v w : BoxSite j r N),
      0<q → q≤alphabet mainD 2048 N → 0<p → p≤alphabet mainD 2048 N →
      0<p' → p'≤alphabet mainD 2048 N → p≤2*p' → p'≤2*p →
      dens (exponent j r N) (floorRadius q w) p'≤
        exp (160*8192+1)*dens (exponent j r N) (floorRadius q v) p := by
  have dp := (scalePos late r).2.1
  filter_upwards [PhysicalOuterComparison.compare rh 8192 (by norm_num),scales late mem,
    atBox rh late mem 0 1 zero_lt_one,scaleTop.eventually_ge_atTop 1,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0] with N law par anchor a1 Mp jp
  intro q p p' v w qp qc pp pc pp' pc' oct oct'
  let M := fieldHeight j N
  let V := widthAt j r N
  let c := 8*(N.size:ℝ)^11*(noise N:ℝ)/(q:ℝ)
  have cr : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr jp) _))
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))) (Nat.cast_pos.mpr qp)
  have np : 0<fieldDegree j N :=
    Nat.cast_pos.mp (zero_lt_one.trans_le par.2.2.1 : (0:ℝ)<_)
  have ax (u : BoxSite j r N) :
      PhysicalOuterSpan.axis (fieldDegree j N) c u.h u.b u.t=radius q u := by
    dsimp only [PhysicalOuterSpan.axis,radius,outer,fieldDegree,c]
    ring
  have A (u : BoxSite j r N) (k : ℕ) (kp : 0<k) (kc : k≤alphabet mainD 2048 N) := by
    have z0 : 0≤radius q u := by unfold radius outer; positivity
    exact anchor q k qp qc kp kc u (radius q u)
      (by rw [rpow_zero,mul_one];exact div_le_self z0 (by norm_num)) le_rfl
  have va := A v p pp pc
  have wa := A w p' pp' pc'
  have ng : (fieldDegree j N:ℝ)≤2048*rootScale N := par.2.2.2.1.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans a1))
  have fr := PhysicalOuterSpan.box (n:=fieldDegree j N) (a:=rootScale N)
    (c:=c) (M:=(M:ℝ)) (V:=(V:ℝ)) (h:=(v.h:ℝ)) (h':=(w.h:ℝ))
    (b:=(v.b:ℝ)) (b':=(w.b:ℝ)) (t:=v.t) (t':=w.t) (p:=p) (p':=p')
    a1 np ng cr (Nat.cast_pos.mpr Mp)
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide)) : (0:ℝ)<V)
    v.low (by exact_mod_cast v.high) w.low (by exact_mod_cast w.high)
    v.left (Nat.cast_le.mpr v.right) w.left (Nat.cast_le.mpr w.right) v.t0 v.t1 w.t0 w.t1
    pp pp' oct oct' (by rw [ax v];exact va.1) (by rw [ax w];exact wa.1)
  rw [ax v,ax w] at fr
  have ul : rootScale N≤10*index (exponent j r N) (floorRadius q v) p := by
    have s := va.2.2.1
    change rootScale N≤2*index (exponent j r N) (floorRadius q v) p at s
    linarith only [a1,s]
  exact law _ _ _ _ _ pp va.2.1 pp' wa.2.1 ul va.2.2.2.1 par.1 par.2.1 fr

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

theorem axisCompare {j : ℕ} {r : Row} {N q : ℕ}
    (v : BoxSite j r N) :
    let X := outer (du j) N q v.h v.b v.t
    let E := edge j r N q v.b
    X≤(fieldDegree j N:ℝ)*E ∧ E≤8*X := by
  let n := fieldDegree j N
  let M := fieldHeight j N
  let V := widthAt j r N
  let C := 8*(N.size:ℝ)^11*(noise N:ℝ)*(v.b:ℝ)^(n-1)/(q:ℝ)
  have C0 : 0≤C := by dsimp only [C]; positivity
  have hp : (v.h:ℝ)≤(M:ℝ)*V := by exact_mod_cast v.high
  have hi : (M:ℝ)*V≤8*(v.h:ℝ) := by linarith only [v.low]
  have np : 0<n := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have lo := FifthHighEndpoint.rowLower np v.t
  have up := FifthHighEndpoint.rowUpper np v.t0 v.t1
  have ex : edge j r N q v.b=C*((M:ℝ)*V) := by
    dsimp only [edge,outer,C,n,M,V,fieldDegree]
    rw [rowZero (n:=degree (du j) N) np,Nat.cast_mul,mul_one]
    ring
  have ax : outer (du j) N q v.h v.b v.t = C*((v.h:ℝ)*‖EvaluationPlane.row n v.t‖) := by
    dsimp only [outer,C,n,fieldDegree]
    ring!
  dsimp only
  rw [ax,ex]
  constructor
  · have first := mul_le_mul hp up (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc
      _ ≤ C*(((M:ℝ)*V)*(n:ℝ)) := mul_le_mul_of_nonneg_left first C0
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


theorem sharpParent (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,∀v : BoxSite j r N,
      0<q → q≤alphabet mainD 2048 N → 0<p → p≤parentAt j r N →
      let e := exponent j r N
      let X := floorRadius q v
      let E := ⌊edge j r N q v.b⌋₊
      |dens e X p-dens e E p|≤(2*OriginalScalarScoreTypical.delta N)*dens e E p := by
  filter_upwards [OriginalScalarShiftTypical.shifted rh,
    atBox rh late mem 0 1 zero_lt_one,scales late mem,
    IntegerInputScales.schedule 2,geometry] with N shift anchors par sch geo
  intro q p v qp qc pp pc e X E
  let v' := refAt (j:=j) (r:=r) (N:=N) v
  have pCap := pc.trans par.2.2.2.2.1
  have info (u : BoxSite j r N) := by
    let z := radius q u
    have z0 : 0≤z := by dsimp only [z,radius,outer];positivity
    exact anchors q p qp qc pp pCap u z
      (by rw [rpow_zero,mul_one];exact div_le_self z0 (by norm_num)) le_rfl
  have hX := info v
  have hE := info v'
  change 0<X ∧ p≤X ∧ rootScale N≤2*index e X p ∧ index e X p≤_ ∧ _ at hX
  change 0<E ∧ p≤E ∧ rootScale N≤2*index e E p ∧ index e E p≤_ ∧ _ at hE
  have Ix : index e X p≤3*rootScale N := hX.2.2.2.1
  have Ie : index e E p≤3*rootScale N := hE.2.2.2.1
  have dpX := densityPos (e:=e) pp hX.2.1
  have dpE := densityPos (e:=e) pp hE.2.1
  have ax := axisCompare (q:=q) v
  have ax₁ := floorFactor hX.1 hE.1 (Nat.cast_nonneg (fieldDegree j N)) ax.1
  have ax₂ := floorFactor hE.1 hX.1 (by norm_num : (0:ℝ)≤8) ax.2
  change (X:ℝ)≤(2*(fieldDegree j N:ℝ))*(E:ℝ) at ax₁
  change (E:ℝ)≤(2*(8:ℝ))*(X:ℝ) at ax₂
  have a0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have Y0 : 0≤levelY e := (mul_nonneg (by norm_num) (mul_nonneg a0 (zero_le_one.trans geo.2.1))).trans par.1
  have W0 := Y0.trans par.2.1
  have capH : H N≤20*levelY e := by linarith only [par.1,Y0]
  have capW : levelY e≤20*workScale N := by linarith only [par.2.1,W0]
  have dLe : (fieldDegree j N:ℝ)≤2*D N := par.2.2.2.1.trans (mul_le_mul_of_nonneg_left
    (by change (D N)^(1/3:ℝ)≤D N
        nth_rw 2 [←rpow_one (D N)]
        exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)) (by norm_num))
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
  · have law := shift e E X p hX.1 xe pp
      (hE.2.2.1.trans (by linarith only [hE.2.2.1,a0])) (by linarith only [Ie,a0]) capH capW capE dpX dpE
    exact law.trans (mul_le_mul_of_nonneg_right (by linarith only [δ0]) dpE.le)
  · have law := shift e X E p hE.1 ex pp
      (hX.2.2.1.trans (by linarith only [hX.2.2.1,a0])) (by linarith only [Ix,a0]) capH capW capX dpE dpX
    have Lb := neg_le_of_abs_le law
    rw [abs_sub_comm] at law
    have h : dens e X p≤2*dens e E p := by
      have z := mul_le_mul_of_nonneg_right δh dpX.le
      change -(δ*dens e X p)≤dens e E p-dens e X p at Lb
      linarith only [Lb,z]
    exact law.trans ((mul_le_mul_of_nonneg_left h δ0).trans_eq (by ring))


end LateAuxiliaryOuterComparison
#print axioms LateAuxiliaryOuterComparison.boundedParent
#print axioms LateAuxiliaryOuterComparison.sharpParent
