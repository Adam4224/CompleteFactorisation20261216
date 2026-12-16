module

public import FirstInternalWeighted
public import FifthChildSignedPair
public import FifthChildAnyModulus
public import OriginalSignedRootTape

@[expose] public section

/-! Astra 6.2. Complete reflected weighted mesh for the first internal
fifth-window parent, with the true original conditioned coefficient law. -/
noncomputable section
namespace FirstInternalWeightedMesh

open Real Filter Finset IntegerInputScales FifthChildAlgebra FifthWindowCase
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open CoefficientRectangles PhysicalSignedPartition PhysicalGeometricCells
open PhysicalPointTest SignedPhysicalScore
open scoped Classical BigOperators Topology

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

private theorem Blarge (b : ℝ) : ∀ᶠ N : ℕ in atTop,b≤B N := by
  let m := ⌈max 1 b⌉₊
  filter_upwards [eventually_ge_atTop (2^(2^m):ℕ)] with N large
  have first : 2^m<N.size := Nat.lt_size.mpr large
  have second : m<N.size.size := Nat.lt_size.mpr first.le
  have mb : b≤(m:ℝ) := (le_max_right 1 b).trans (Nat.le_ceil _)
  have n : (m:ℝ)≤N.size.size := Nat.cast_le.mpr second.le
  have t : (1:ℝ)≤10+N.size.size := by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)]
  unfold B
  exact (by linarith only [mb,n] : b≤10+(N.size.size:ℝ)).trans (le_self_pow₀ t (by decide : 3≠0))

def meshExponent (C : ℝ) := 6711+128*(C+1)

theorem absorbFixedExponent (E : ℝ) :
    ∀ᶠ N : ℕ in atTop,(D N)^(-8*B N+E)≤(D N)^(-7*B N) := by
  filter_upwards [Blarge E,geometry] with N Bbig g
  exact rpow_le_rpow_of_exponent_le g.1 (by linarith only [Bbig])

theorem gaussianReserve (A C : ℝ) (Az : 0≤A) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ h h' : ℕ,0<h → 0<h' → h≤N → h'≤N →
    let E := SignedCellNormalization.envelope A 3328 (D N)
    let S := 32*(C+1)*L N
    74*(E*((h.size:ℝ)*exp (4+S))*(E*((h'.size:ℝ)*exp (4+S))))*(D N)^(-8*B N)
      ≤(D N)^(-8*B N+meshExponent C)/2 := by
  let a := 2000*(1+A)
  let c := 74*a^2*exp 8
  let M := 6710+128*(C+1)
  filter_upwards [Dtop.eventually_ge_atTop (max 3 (2*c)),geometry,
    InputDegreeScale.logTop.eventually_ge_atTop 1] with N dlarge geom logN
  intro h h' hp hp' hn hn' E S
  let d := D N
  have d1 : 1≤d := geom.1
  have dp := zero_lt_one.trans_le d1
  have d3 : 3≤d := (le_max_left 3 _).trans dlarge
  have bd : log (N:ℝ)≤d^2 := by
    have eq : d*lam N=log (N:ℝ) := div_mul_cancel₀ _ (zero_lt_one.trans_le geom.2.1).ne'
    rw [←eq,pow_two]
    exact mul_le_mul_of_nonneg_left geom.2.2.2.2 dp.le
  have sz (j : ℕ) (jp : 0<j) (jn : j≤N) : (j.size:ℝ)≤d^3 := by
    have jl := log_le_log (Nat.cast_pos.mpr jp) (Nat.cast_le.mpr jn)
    have gain := mul_le_mul_of_nonneg_right d3 (sq_nonneg d)
    nlinarith only [logSize jp,jl,gain,bd,logN]
  have llog : L N≤2*log d := by
    change log (2*d)≤_
    rw [log_mul (by norm_num) dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((by norm_num : (2:ℝ)≤3).trans d3)]
  have sl : S≤64*(C+1)*log d := by
    dsimp only [S]
    nlinarith only [mul_le_mul_of_nonneg_left llog (show 0≤32*(C+1) by linarith only [C0])]
  have rad : exp (4+S)≤exp 4*d^(64*(C+1)) := by
    rw [rpow_def_of_pos dp,←exp_add,exp_le_exp];linarith only [sl]
  have left := mul_le_mul (sz h hp hn) rad (exp_pos _).le (pow_nonneg dp.le _)
  have right := mul_le_mul (sz h' hp' hn') rad (exp_pos _).le (pow_nonneg dp.le _)
  have Ez : 0≤E := by dsimp only [E,SignedCellNormalization.envelope]; positivity
  have m1 := mul_le_mul (mul_le_mul_of_nonneg_left left Ez) (mul_le_mul_of_nonneg_left right Ez)
    (mul_nonneg Ez (mul_nonneg (Nat.cast_nonneg h'.size) (exp_pos _).le))
    (mul_nonneg Ez (mul_nonneg (pow_nonneg dp.le 3)
      (mul_nonneg (exp_pos _).le (rpow_nonneg dp.le _))))
  have simplify : 74*(E*(d^3*(exp 4*d^(64*(C+1))))*(E*(d^3*(exp 4*d^(64*(C+1))))))
      =c*d^M := by
    have eq : E=a*d^(3352:ℝ) := by
      dsimp only [E,SignedCellNormalization.envelope,a,d]
      norm_num
    rw [eq,←rpow_natCast d 3]
    have ar : (d^(3352:ℝ)*d^(3:ℝ)*d^(64*(C+1)))^2=d^M := by
      rw [←rpow_add dp,←rpow_add dp,←rpow_natCast _ 2,←rpow_mul dp.le]
      congr 1
      dsimp only [M]
      ring
    have ex : (exp 4)^2=exp 8 := by rw [pow_two,←exp_add];norm_num
    rw [←ar]
    dsimp only [c]
    rw [←ex]
    norm_num only [Nat.cast_ofNat]
    ring
  have cap : c*d^M≤d^(M+1)/2 := by
    have cover : 2*c≤d := (le_max_right 3 _).trans dlarge
    have b := mul_le_mul_of_nonneg_right cover (rpow_nonneg dp.le M)
    have eq : d*d^M=d^(M+1) := by
      calc
        _=d^(1:ℝ)*d^M := by rw [rpow_one]
        _=d^(1+M) := (rpow_add dp _ _).symm
        _=_ := by rw [add_comm]
    rw [eq] at b
    linarith only [b]
  have core := ((mul_le_mul_of_nonneg_left m1 (by norm_num : (0:ℝ)≤74)).trans_eq simplify).trans cap
  apply (mul_le_mul_of_nonneg_right core (rpow_nonneg dp.le _)).trans_eq
  calc
    d^(M+1)/2*d^(-8*B N)=(d^(M+1)*d^(-8*B N))/2 := by ring
    _=d^(-8*B N+meshExponent C)/2 := by
      rw [←rpow_add dp]
      congr 2
      dsimp only [M,meshExponent]
      ring

theorem omissionReserve :
    ∀ᶠ N : ℕ in atTop,∀a b : ℝ,exp (-(1538*H N))≤a → exp (-(1538*H N))≤b →
    2*exp (-(FifthRadialDensity.stripDebt N+H N))≤a*b*(D N)^(-8*B N)/2 := by
  filter_upwards [IntegerInputScales.schedule 0,geometry] with N sc geom
  intro a b ax bx
  have dPos := zero_lt_one.trans_le geom.1
  have h1 : 1≤H N :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow geom.1 (by norm_num)) geom.2.1
  have l1 : 1≤L N := by linarith only [sc.2.1]
  have budget : 8*B N*log (D N)≤H N := by
    have cost := sc.2.2.2.2.2.2.2.1
    have base := sc.2.2.2.2.2.2.1
    have fit : (L N)^5≤(L N)^16 := pow_le_pow_right₀ l1 (by decide)
    linarith only [cost,base,fit,pow_nonneg (zero_le_one.trans l1) 5]
  have bz := mul_nonneg (zero_le_one.trans sc.2.2.2.2.1) (log_nonneg geom.1)
  have r0 : 0≤ShortScoreDenominator.R N := rpow_nonneg dPos.le _
  have exponent : log 4-(FifthRadialDensity.stripDebt N+H N)≤
      -(3076*H N)+(-8*B N)*log (D N) := by
    change log 4-(4096*H N+80*ShortScoreDenominator.R N+H N)≤_
    nlinarith only [budget,bz,r0,h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have paid := exp_le_exp.mpr exponent
  rw [exp_add (-(3076*H N)),exp_sub,exp_log (by norm_num : (0:ℝ)<4)] at paid
  rw [mul_comm (-8*B N) (log (D N)),←rpow_def_of_pos dPos] at paid
  have mult := mul_le_mul ax bx (exp_pos _).le ((exp_pos _).le.trans ax)
  rw [←exp_add,show -(1538*H N)+ -(1538*H N)= -(3076*H N) by ring] at mult
  have pay := mul_le_mul_of_nonneg_right mult (rpow_nonneg dPos.le (-8*B N))
  rw [div_eq_mul_inv,←exp_neg] at paid
  nlinarith only [pay,paid]

theorem fittedTransfer (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (C0 : 0≤C) (ωpos : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
      (form : PhysicalCommonContent.FieldForm g n r a),
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    |(g.a:ℝ)/g.b|≤11/12 → |(g.A:ℝ)/g.B|≤11/12 →
    1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| →
    ∀ (G : FifthMeshCover.Mesh (a.h.natAbs*r.k.natAbs))
      (G' : FifthMeshCover.Mesh (a.h'.natAbs*r.k.natAbs))
      (left : ∀i : G.Slot,Fit N C (leftWindow g n r a (G.chart i)) a.h.natAbs)
      (right : ∀i : G'.Slot,Fit N C (rightWindow g n r a (G'.chart i)) a.h'.natAbs)
      (P P' : ℕ) (weight weight' : ℕ→ℝ) (yP : cutoff N≤P) (yP' : cutoff N≤P')
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1)
      (wt' : ∀p∈CompleteBandMoment.band P',ω≤weight' p ∧ weight' p≤1),
    2*P≤childY N → 2*P'≤childY N →
    (∀i,let w := leftWindow g n r a (G.chart i)
      ShortScorePhysicalWidth.outer N (left i).q a.h.natAbs (left i).b (left i).t=G.X ∧
        G.X=8*(N.size:ℝ)^11*w.width ∧ |w.center|≤G.X) →
    (∀i,let w := rightWindow g n r a (G'.chart i)
      ShortScorePhysicalWidth.outer N (right i).q a.h'.natAbs (right i).b (right i).t=G'.X ∧
        G'.X=8*(N.size:ℝ)^11*w.width ∧ |w.center|≤G'.X) →
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    let o' : Request (secondBits N) := .band P' ω weight' yP' ωpos wt'
    let d := ref o ⌊G.X⌋₊ a.h.natAbs
    let d' := ref o' ⌊G'.X⌋₊ a.h'.natAbs
    let f := SinglePointResidual.read o a.h.natAbs N G.grid.J 2050 G.X G.grid.r
    let f' := SinglePointResidual.read o' a.h'.natAbs N G'.grid.J 2050 G'.X G'.grid.r
    let F := tests g n r a f f'
    let W := PhysicalCoefficientGrid.weight g n r a
    let Z := FifthMeshCover.rectangles g n r a G G'
    let outside := (∑'p : {p // p∉Z},W p.val)/(∑'p,W p)
    exp (-(1538*H N))≤d ∧ exp (-(1538*H N))≤d' ∧ (∀m,|f m|≤1 ∧ |f' m|≤1) ∧
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
      (allowed g n r) F|≤d*d'*(D N)^(-8*B N+meshExponent C)/2+outside+
      ((1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1) := by
  obtain ⟨A,Az,box⟩ := FirstInternalWeighted.signedRectangle rh grh C ω C0 ωpos
  filter_upwards [box,FirstInternalWeighted.anchorPrices rh grh C ω C0 ωpos,
    FirstInternalWeighted.makeCell C C0,FirstInternalWeighted.geometryPrices C C0 0,
    gaussianReserve A C Az C0,geometry] with N pair refs cell geo reserve geom
  intro g n r a form ul ur sl sr gap G G' left right P P' weight weight' yP yP' wt wt'
    Py Py' fit fit' o o' d d' f f' F W Z outside
  let h := a.h.natAbs
  let h' := a.h'.natAbs
  let kp := Int.natAbs_pos.mpr (kNonzero g n r)
  let E := SignedCellNormalization.envelope A 3328 (D N)
  let S := 32*(C+1)*L N
  let ε := d*d'*(D N)^(-8*B N+meshExponent C)/2
  obtain ⟨K,m,Kp,split,cop,cop',supp,supp'⟩ := FifthFittedRectangle.sharedSplit g n r a form
  have lr (i : G.Slot) := refs (left i) P weight yP wt Py
  have rr (i : G'.Slot) := refs (right i) P' weight' yP' wt' Py'
  have fst : 0<G.grid.J := (ShortScorePhysicalWidth.equalSteps G.η0 G.η1 G.room).1
  have snd : 0<G'.grid.J := (ShortScorePhysicalWidth.equalSteps G'.η0 G'.η1 G'.room).1
  let i₀ : G.Slot := (⟨0,fst⟩,true)
  let j₀ : G'.Slot := (⟨0,snd⟩,true)
  have dL := (lr i₀).2.2
  have dR := (rr j₀).2.2
  rw [(fit i₀).1] at dL
  rw [(fit' j₀).1] at dR
  change exp (-(1538*H N))≤d at dL
  change exp (-(1538*H N))≤d' at dR
  have d0 := (exp_pos _).le.trans dL
  have d0' := (exp_pos _).le.trans dR
  have eps0 : 0≤ε := div_nonneg
    (mul_nonneg (mul_nonneg d0 d0') (rpow_nonneg (zero_le_one.trans geom.1) _)) (by norm_num)
  have hN := (geo (left i₀) K P Kp ⟨m,split⟩ yP Py).2.2.1
  have hN' := (geo (right j₀) K P' Kp ⟨m,split⟩ yP' Py').2.2.1
  have nz := reserve h h' (left i₀).hp (right j₀).hp hN hN'
  have leftNode (i : G.Slot) :
      (left i).x=node G.X G.grid.r (i.1.val+1) := by
    have eq := (left i).start
    change node G.X G.grid.r (i.1.val+1)+1=(left i).x+1 at eq
    omega
  have rightNode (i : G'.Slot) :
      (right i).x=node G'.X G'.grid.r (i.1.val+1) := by
    have eq := (right i).start
    change node G'.X G'.grid.r (i.1.val+1)+1=(right i).x+1 at eq
    omega
  have lf (i : Fin G.grid.J) : 0≤correctedRef o h (node G.X G.grid.r (i.val+1)) := by
    let j : G.Slot := (i,true)
    have c := (lr j).1
    rw [leftNode j] at c
    exact c
  have rf (i : Fin G'.grid.J) : 0≤correctedRef o' h' (node G'.X G'.grid.r (i.val+1)) := by
    let j : G'.Slot := (i,true)
    have c := (rr j).1
    rw [rightNode j] at c
    exact c
  have allUnits (m : ℕ) : |f m|≤1 ∧ |f' m|≤1 :=
    ⟨SinglePointResidual.unit _ _ _ _ _ _ _ lf m,SinglePointResidual.unit _ _ _ _ _ _ _ rf m⟩
  have small (j : ℚ×ℚ) : |F j|≤1 := by
    change |f _*f' _|≤1
    rw [abs_mul]
    exact (mul_le_mul (SinglePointResidual.unit _ _ _ _ _ _ _ lf _)
      (SinglePointResidual.unit _ _ _ _ _ _ _ rf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let I := G.Slot×G'.Slot
  let rect := FifthMeshCover.rectangle g n r a G G'
  refine ⟨dL,dR,allUnits,?_⟩
  apply PhysicalCoefficientLaw.assembled g n r a (univ : Finset I) rect
    (by simpa only [coe_univ] using FifthMeshCover.groundDisjoint g n r a G G') F small eps0
  · intro i _
    let l := left i.1
    let t := right i.2
    let xi := G.chart i.1
    let yi := G'.chart i.2
    obtain ⟨ux,uy⟩ := FifthSignedRectangle.nativeUnits g n r a xi yi ul ur
    obtain ⟨lcell,lx,lo,_⟩ := cell l P m ω weight yP ωpos wt Kp split cop supp ux Py
    obtain ⟨rcell,rx,ro,_⟩ := cell t P' m ω weight' yP' ωpos wt' Kp split cop' supp' uy Py'
    obtain ⟨eqX,xExt,xCenter⟩ := fit i.1
    obtain ⟨eqY,yExt,yCenter⟩ := fit' i.2
    have b := pair g n r a form ul ur sl sr gap xi yi l t P P' weight weight' yP yP' wt wt' Py Py'
      (eqX.trans xExt) (xCenter.trans_eq eqX.symm) (eqY.trans yExt) (yCenter.trans_eq eqY.symm)
    let dl := correctedRef o h l.x
    let dt := correctedRef o' h' t.x
    have lref := lr i.1
    have rref := rr i.2
    rw [eqX] at lref
    rw [eqY] at rref
    have E0 : 0≤E := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [Az]))
      (rpow_nonneg (zero_le_one.trans geom.1) _)
    have q0 : 0≤(D N)^(-8*B N) := rpow_nonneg (zero_le_one.trans geom.1) _
    have lu := mul_le_mul_of_nonneg_left lref.2.1 E0
    have ru := mul_le_mul_of_nonneg_left rref.2.1 E0
    have prod := mul_le_mul lu ru (mul_nonneg E0 rref.1)
      (mul_nonneg E0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le) d0))
    have value : 74*(E*dl*(E*dt))*(D N)^(-8*B N)≤ε := by
      have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ)≤74)) q0
      have b := mul_le_mul_of_nonneg_right nz (mul_nonneg d0 d0')
      change 74*(E*((h.size:ℝ)*exp (4+S))*(E*((h'.size:ℝ)*exp (4+S))))*(D N)^(-8*B N)*(d*d')≤
        (D N)^(-8*B N+meshExponent C)/2*(d*d') at b
      change _≤d*d'*(D N)^(-8*B N+meshExponent C)/2
      nlinarith only [a,b]
    have equality : ∀p∈rect i,F (point g n r p)=
        tests g n r a (ScheduledSignedWindow.actualResidual lcell N 2050)
          (ScheduledSignedWindow.actualResidual rcell N 2050) (point g n r p) := by
      intro p hp
      have edges := PhysicalPairResidual.inIntervals kp (leftWindow g n r a xi) (rightWindow g n r a yi) hp
      have p1 := (CoefficientCellLaw.matched g n r a xi yi f f' p).2
      have p2 := (CoefficientCellLaw.matched g n r a xi yi (ScheduledSignedWindow.actualResidual lcell N 2050)
        (ScheduledSignedWindow.actualResidual rcell N 2050) p).2
      change tests g n r a f f' _=_
      rw [←p1,←p2]
      exact congrArg₂ (·*·)
        (SinglePointResidual.range lcell o N 2050 G.grid i.1 lo rfl rfl _ edges.1)
        (SinglePointResidual.range rcell o' N 2050 G'.grid i.2 ro rfl rfl _ edges.2)
    have eqSum := sum_congr (s₁:=rect i) rfl (fun p hp => congrArg (fun z => W p*z) (equality p hp))
    rw [eqSum]
    have positive : 0≤∑p∈rect i,W p := sum_nonneg (fun p _ => (exp_pos _).le)
    have price := mul_le_mul_of_nonneg_right value positive
    change _≤_ at b
    unfold ScheduledSignedWindow.actualResidual
    rw [lx,lo,rx,ro]
    exact b.trans price
  · have w := (PhysicalCoefficientLaw.facts g n r a).2
    exact (div_le_iff₀ w).mp (show (∑'p : {p // p∉Z},W p.val)/(∑'p,W p)≤outside from le_rfl)

private theorem positiveCast (z : ℤ) (zp : 0<z) : (z.natAbs:ℝ)=(z:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr zp)]

/-- The full reflected grid with the actual internal coefficient width
and every native phase. The only pair guards are the deterministic
height, slope, anchor and separation tests. -/
theorem completeMesh (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (Cp : 0<C) (ωpos : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
      (_form : PhysicalCommonContent.FieldForm g n r a),
    n+2=mainDegree N → r.q.natAbs≤childY N →
    g.width=(childV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (childV N:ℝ)/2≤(g.b:ℝ) → (childV N:ℝ)/2≤(g.B:ℝ) →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    ∀ (P P' : ℕ) (weight weight' : ℕ→ℝ) (yP : cutoff N≤P) (yP' : cutoff N≤P')
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1)
      (wt' : ∀p∈CompleteBandMoment.band P',ω≤weight' p ∧ weight' p≤1),
    2*P≤childY N → 2*P'≤childY N →
    let s := (g.a:ℝ)/g.b
    let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n r
    let x := X g n r a j
    let y := Y g n r a j
    let A := FifthChildRadial.outerWidth N x.width
    let B := FifthChildRadial.outerWidth N y.width
    |x.center|≤A/2 → |y.center|≤B/2 →
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    let o' : Request (secondBits N) := .band P' ω weight' yP' ωpos wt'
    let d := ref o ⌊A⌋₊ a.h.natAbs
    let d' := ref o' ⌊B⌋₊ a.h'.natAbs
    let f := SinglePointResidual.read o a.h.natAbs N (FifthChildSignedPair.bins N C) 2050 A (FifthChildSignedPair.mesh N C)
    let f' := SinglePointResidual.read o' a.h'.natAbs N (FifthChildSignedPair.bins N C) 2050 B (FifthChildSignedPair.mesh N C)
    let F := tests g n r a f f'
    exp (-(1538*H N))≤d ∧ exp (-(1538*H N))≤d' ∧ (∀m,|f m|≤1 ∧ |f' m|≤1) ∧
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
      (allowed g n r) F|≤d*d'*(D N)^(-8*IntegerInputScales.B N+meshExponent C) := by
  filter_upwards [fittedTransfer rh grh C ω Cp.le ωpos,FifthChildSignedPair.allWidths C Cp,
    FifthChildSignedPair.meshCell C Cp,FifthChildAlgebra.meshRoom C Cp,FifthChildRadial.actualOmitted C Cp,
    FifthRetainedPair.gaussianDebtsNarrow,omissionReserve,actualRanges,geometry,eventually_gt_atTop (0:ℕ)]
    with N transfer widths cell room omission gaussian reserve ranges geo np
  intro g n r a form degree qY box sigma ul ur strip strip' height height'
    P P' weight weight' yP yP' wt wt' Py Py' s t s0 s1 t0 t1 gap j x y A B xc yc o o' d d' f₀ f₀' F
  let q := r.q.natAbs
  let k := r.k.natAbs
  have qp := Int.natAbs_pos.mpr r.qpos.ne'
  have hp := Int.natAbs_pos.mpr a.hpos.ne'
  have hp' := Int.natAbs_pos.mpr a.h'pos.ne'
  have kp := Int.natAbs_pos.mpr (kNonzero g n r)
  have det : q*k≤2*(childV N)^2 := fullDeterminantSize g n r (childV N) box.le
  have lo : (childV N:ℝ)/2≤g.b.natAbs := by rw [positiveCast g.b a.bpos]; exact strip
  have lo' : (childV N:ℝ)/2≤g.B.natAbs := by rw [positiveCast g.B a.Bpos]; exact strip'
  have ub : g.b.natAbs≤childV N := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←box]; exact g.bb)
  have ub' : g.B.natAbs≤childV N := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←box]; exact g.bB)
  have e₁ : ShortScorePhysicalWidth.outer N q a.h.natAbs g.b.natAbs s=A :=
    FifthSeparatedPair.extent N n g r.q a.h g.b s r.qpos a.hpos a.bpos degree sigma
  have e₂ : ShortScorePhysicalWidth.outer N q a.h'.natAbs g.B.natAbs t=B :=
    FifthSeparatedPair.extent N n g r.q a.h' g.B t r.qpos a.h'pos a.Bpos degree sigma
  have sn : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Ap : 0<A := mul_pos (mul_pos (by norm_num) (pow_pos sn 11)) x.wp
  have Bp : 0<B := mul_pos (mul_pos (by norm_num) (pow_pos sn 11)) y.wp
  have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sU := s1.trans (show (11/12:ℝ)≤1 by norm_num)
  have tU := t1.trans (show (11/12:ℝ)≤1 by norm_num)
  have wx := widths q _ _ k s qp hp kp qY lo ub det s0 sU height
  have wy := widths q _ _ k t qp hp' kp qY lo' ub' det t0 tU height'
  dsimp only at wx wy
  rw [e₁] at wx
  rw [e₂] at wy
  let G : FifthMeshCover.Mesh (a.h.natAbs*k) :=
    ⟨A,cutoff N,C,FifthChildSignedPair.eta N,Ap.le,yp,room.1,room.2.1,room.2.2,fun i => wx i i.isLt⟩
  let G' : FifthMeshCover.Mesh (a.h'.natAbs*k) :=
    ⟨B,cutoff N,C,FifthChildSignedPair.eta N,Bp.le,yp,room.1,room.2.1,room.2.2,fun i => wy i i.isLt⟩
  have a₁ := cell q _ _ k s qp hp kp qY lo ub det s0 sU height
  have a₂ := cell q _ _ k t qp hp' kp qY lo' ub' det t0 tU height'
  dsimp only at a₁ a₂
  rw [e₁] at a₁
  rw [e₂] at a₂
  let f (i : G.Slot) := Classical.choice (a₁ i.1.val i.1.isLt (leftWindow g n r a (G.chart i)) rfl rfl rfl)
  let f' (i : G'.Slot) := Classical.choice (a₂ i.1.val i.1.isLt (rightWindow g n r a (G'.chart i)) rfl rfl rfl)
  have sizeX (i : G.Slot) : let w := leftWindow g n r a (G.chart i)
      ShortScorePhysicalWidth.outer N (f i).toFit.q a.h.natAbs (f i).toFit.b (f i).toFit.t=G.X ∧
        G.X=8*(N.size:ℝ)^11*w.width ∧ |w.center|≤G.X :=
    ⟨(f i).radius,rfl,xc.trans (half_le_self Ap.le)⟩
  have sizeY (i : G'.Slot) : let w := rightWindow g n r a (G'.chart i)
      ShortScorePhysicalWidth.outer N (f' i).toFit.q a.h'.natAbs (f' i).toFit.b (f' i).toFit.t=G'.X ∧
        G'.X=8*(N.size:ℝ)^11*w.width ∧ |w.center|≤G'.X :=
    ⟨(f' i).radius,rfl,yc.trans (half_le_self Bp.le)⟩
  obtain ⟨floor,floor',allUnits,bound⟩ := transfer g n r a form ul ur (by rwa [abs_of_nonneg s0])
    (by rwa [abs_of_nonneg t0]) gap G G' (fun i => (f i).toFit) (fun i => (f' i).toFit)
    P P' weight weight' yP yP' wt wt' Py Py' sizeX sizeY
  let W := PhysicalCoefficientGrid.weight g n r a
  let keep := FifthMeshCover.rectangles g n r a G G'
  let outside := (∑'p : {p // p∉keep},W p.val)/(∑'p,W p)
  let O := PhysicalPairOmission.outside g n r a (N.size:ℝ)
    (FifthChildRadial.lowRadius N C x.width) (FifthChildRadial.lowRadius N C y.width)
  have bit1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have bit11 := pow_le_pow_right₀ bit1 (by norm_num : 1≤11)
  rw [pow_one] at bit11
  have rad (v : ℝ) (v0 : 0≤v) : (N.size:ℝ)*v≤8*(N.size:ℝ)^11*v/2 := by
    have a := mul_le_mul_of_nonneg_right bit11 v0
    have b := mul_nonneg (pow_nonneg (Nat.cast_nonneg N.size : (0:ℝ)≤N.size) 11) v0
    linarith only [a,b]
  have low (v : ℝ) (v0 : 0≤v) : v/(cutoff N:ℝ)^C≤2*v/(cutoff N:ℝ)^C := by
    apply div_le_div_of_nonneg_right _ (rpow_nonneg yp.le C)
    linarith only [v0]
  have covers (p : Tags g n r) (no : p∉keep) : p∈O :=
    FifthMeshCover.outsideOfMissing g n r a G G' p xc (rad _ x.wp.le) yc (rad _ y.wp.le)
      (low A Ap.le) (low B Bp.le) no
  have ws := PhysicalCoefficientLaw.facts g n r a
  have charge := PhysicalPairOmission.complement W (fun _ => (exp_pos _).le) ws.1 ws.2 keep O covers
    (le_refl (PhysicalGaussianTails.odds W O))
  have comp : outside≤PhysicalGaussianTails.odds W O := (div_le_iff₀ ws.2).mpr charge
  have omitted := omission g n r a degree qY box sigma strip strip' s0 s1 t0 t1 height height'
  have err := gaussian g n degree (box.le.trans (Nat.cast_le.mpr ranges.widthHigh)) sigma
  have vanishes := reserve d d' floor floor'
  have twoPos := mul_nonneg ((exp_pos _).le.trans floor) ((exp_pos _).le.trans floor')
  have ePos : 0≤meshExponent C := by dsimp only [meshExponent];linarith only [Cp.le]
  have rate := rpow_le_rpow_of_exponent_le geo.1
    (show -8*IntegerInputScales.B N≤ -8*IntegerInputScales.B N+meshExponent C by linarith only [ePos])
  have vanishes' := vanishes.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rate twoPos) (by norm_num : (0:ℝ)≤2))
  let debt := FifthRadialDensity.stripDebt N+H N
  have total : outside+((1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1)≤2*exp (-debt) := by
    have c := comp.trans omitted
    change outside≤64*GaussianSlice.tail (N.size:ℝ)+exp (-debt) at c
    have e := err.1
    have f := err.2
    change 64*GaussianSlice.tail (N.size:ℝ)≤exp (-debt)/2 at e
    change (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-debt)/16 at f
    linarith only [c,e,f,exp_pos (-debt)]
  refine ⟨floor,floor',allUnits,bound.trans ?_⟩
  change d*d'*(D N)^(-8*IntegerInputScales.B N+meshExponent C)/2+outside+
    ((1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1)≤_
  linarith only [total,vanishes']

open FifthIncoming
open FifthChildPairAtSearch (radius strip center)
open FifthChildPointCase (value roughUnit)
open FifthSourcePairCase (fixed)

set_option maxHeartbeats 3800000 in
/-- The complete weighted mesh on the two divided observations of
actual source points, using the shared affine root event. -/
theorem rootedPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (Cp : 0<C) (ωpos : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := childV N
    2<q → q≤childY N → V≤3*M/4 → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
    let f := fixed n Q r c e
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y M V Q r s → w∈childBox q y M V Q r s →
    v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    ∀ (P P' : ℕ) (weight weight' : ℕ→ℝ) (yP : cutoff N≤P) (yP' : cutoff N≤P')
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1)
      (wt' : ∀p∈CompleteBandMoment.band P',ω≤weight' p ∧ weight' p≤1),
    2*P≤childY N → 2*P'≤childY N →
    let a := radius N q Q r v
    let b := radius N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    let o' : Request (secondBits N) := .band P' ω weight' yP' ωpos wt'
    let d := ref o ⌊a⌋₊ h
    let d' := ref o' ⌊b⌋₊ h'
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let u := SinglePointResidual.read o h N (FifthChildSignedPair.bins N C) 2050 a (FifthChildSignedPair.mesh N C)
    let u' := SinglePointResidual.read o' h' N (FifthChildSignedPair.bins N C) 2050 b (FifthChildSignedPair.mesh N C)
    let T := fun x => u (value q Q r f v x)*u' (value q Q r f w x)
    exp (-(1538*H N))≤d ∧ exp (-(1538*H N))≤d' ∧
    (∀x,|T x|≤1) ∧
    |FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ)) id R T|
      ≤ d*d'*(D N)^(-8*B N+meshExponent C) := by
  filter_upwards [completeMesh rh grh C ω Cp ωpos,FifthSourcePairCase.actualScale,actualRanges,center]
    with N mesh σdata ranges cent
  intro n q y Q r prime c e deg M V q2 qY VM hQ hr rough anchor digits bits f fan bin mon fd s hs
    v w hv hw ne gap P P' weight weight' yP yP' wt wt' Py Py' a b h h' o o' d d' R u u' T
  let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
  have vv : PointData q y M V Q r s v := by with_reducible exact @FifthChildAlgebra.pointData q y M V Q r s hQ hr v hv
  have ww : PointData q y M V Q r s w := by with_reducible exact @FifthChildAlgebra.pointData q y M V Q r s hQ hr w hw
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (vv.below.trans_le (denominatorLe vv.denominator)))
  have up : (V:ℝ)≤parentV N := Nat.cast_le.mpr ranges.widthHigh
  have sp := zero_lt_one.trans_le σdata.1
  have z6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have less := GaussianFibres.thetaErrorAntitone (div_pos sp (mul_pos z6 (pow_pos (Vp.trans_le up) 2)))
    (div_le_div_of_nonneg_left sp.le (mul_pos z6 (pow_pos Vp 2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Vp.le up 2) z6.le))
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww ne σdata.1 (less.trans_lt σdata.2)
  let left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  let right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  obtain ⟨root,p,rq,ev,ew,h₁,h₂,_⟩ := FifthChildAnyModulus.commonRootInput f q2 s hs vv ww g left right
  have vx := roughUnit VM hQ s vv f rough fan
    (FifthSourceUnit.binaryParity f v vv.primitive (by omega) bin mon fd)
  have wx := roughUnit VM hQ s ww f rough fan
    (FifthSourceUnit.binaryParity f w ww.primitive (by omega) bin mon fd)
  have ux := FifthSourceUnit.dividedUnit p.base₁ (show IsCoprime p.F p.h by rw [ev,h₁]; exact vx.neg_right)
  have uy := FifthSourceUnit.dividedUnit p.base₂ (show IsCoprime p.F' p.h' by rw [ew,h₂]; exact wx.neg_right)
  let form := FifthSourceUnit.fixedField g root p f Q r v w left right ev ew h₁ h₂
  let z := PhysicalPairOmission.zeroTag g n root
  let ax := X g n root p z
  let ay := Y g n root p z
  have QR : root.q.natAbs=q := by rw [rq]; rfl
  have lx : 8*(N.size:ℝ)^11*ax.width=a := by
    have k := (ShortScorePhysicalWidth.leftAxisRadius N n g root p z deg gs).1.symm
    simpa only [ax,a,radius,QR,h₁,bv,av,Int.cast_natCast,Int.natAbs_natCast] using k
  have ly : 8*(N.size:ℝ)^11*ay.width=b := by
    have k := (FifthSourcePositiveRows.rightAxisRadius N n g root p z deg gs).1.symm
    simpa only [ay,b,radius,QR,h₂,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using k
  have cenx : |ax.center|≤8*(N.size:ℝ)^11*ax.width/2 := by
    rw [lx];change |(p.F:ℝ)/root.q|≤_;rw [rq,ev,Int.cast_natCast]
    exact cent n q y Q r c e s v deg prime.out.pos hQ hr vv anchor digits bits
  have ceny : |ay.center|≤8*(N.size:ℝ)^11*ay.width/2 := by
    rw [ly];change |(p.F':ℝ)/root.q|≤_;rw [rq,ew,Int.cast_natCast]
    exact cent n q y Q r c e s w deg prime.out.pos hQ hr ww anchor digits bits
  obtain ⟨stripv,s₀,s₁⟩ := strip vv
  obtain ⟨stripw,t₀,t₁⟩ := strip ww
  have hstrip := stepBound vv
  have wstrip := stepBound ww
  rw [←h₁] at hstrip
  rw [←h₂] at wstrip
  have rootTop : root.q.natAbs≤childY N := QR ▸ qY
  have gv : (g.a:ℝ)/g.b=(v.1:ℝ)/v.2 := by rw [av,bv]; rfl
  have gw : (g.A:ℝ)/g.B=(w.1:ℝ)/w.2 := by rw [aw,bw]; rfl
  have sv : (V:ℝ)/2≤(g.b:ℝ) := by simpa only [bv,Int.cast_natCast] using stripv
  have sw : (V:ℝ)/2≤(g.B:ℝ) := by simpa only [bw,Int.cast_natCast] using stripw
  have out := mesh g n root p form deg rootTop gV gs ux uy sv sw hstrip wstrip
    P P' weight weight' yP yP' wt wt' Py Py' (gv ▸ s₀) (gv ▸ s₁) (gw ▸ t₀) (gw ▸ t₁)
    (by simpa only [gv,gw] using gap) cenx ceny
  have changeMean := FifthChildAnyModulus.conditionalPlane f q2 s hs vv g root p av bv aw bw rq ev ew h₁ h₂ u u'
  rw [gs] at changeMean
  have la : FifthChildRadial.outerWidth N (X g n root p (PhysicalPairOmission.zeroTag g n root)).width=a := lx
  have lb : FifthChildRadial.outerWidth N (Y g n root p (PhysicalPairOmission.zeroTag g n root)).width=b := ly
  simp only [gs,show p.h.natAbs=h from congrArg Int.natAbs h₁,
    show p.h'.natAbs=h' from congrArg Int.natAbs h₂,la,lb] at out
  obtain ⟨dL,dR,units,price⟩ := out
  have unitL (m : ℕ) : |u m| ≤ 1 := (units m).1
  have unitR (m : ℕ) : |u' m| ≤ 1 := (units m).2
  refine ⟨dL,dR,?_,?_⟩
  · intro x
    change |u _*u' _|≤1
    rw [abs_mul]
    exact (mul_le_mul (unitL _) (unitR _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · change |FibreWeights.conditioned (CoefficientLaw.raw σ) id R
      (fun c => u (value q Q r f v c)*u' (value q Q r f w c))|≤_
    rw [changeMean]
    exact price

/-- The completed dyadic tape uses the same affine root event. Its
normalizing mass is paid once, and its absolute perturbation is below
the signed weighted scale even after division by both references. -/
theorem finiteRootTransfer :
    ∀ᶠ N : ℕ in atTop,∀ (n q Q r : ℕ) [Fact q.Prime],n+2=mainDegree N →
    2<q → q≤childY N → ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q),
    admissible q Q r s → ∀ (T : (Fin (n+2)→ℤ)→ℝ) (d d' E : ℝ),
    (∀x,|T x|≤1) → exp (-(1538*H N))≤d → exp (-(1538*H N))≤d' →
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let σ := ShortScorePhysicalWidth.sigma N
    let μ := FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id R T
    |μ|≤d*d'*(D N)^(-8*B N+E) →
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |OriginalSignedRootTape.finiteMean N.size σ R T|≤d*d'*((D N)^(-8*B N+E)+(D N)^(-8*B N)) := by
  filter_upwards [FifthChildRootLaw.width,FifthOwnSeparated.coefficientPrices,
    OriginalSignedRootTape.precisionRate 1538 (by norm_num),actualRanges,geometry,eventually_gt_atTop (0:ℕ)]
    with N width sizes error ranges geom n0
  intro n q Q r prime deg odd qY f s hs T d d' E small dx dy R σ μ signed mass
  have qLog : log (q:ℝ)≤W N := (log_le_log (Nat.cast_pos.mpr prime.out.pos)
    (Nat.cast_le.mpr qY)).trans (by
      simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using ranges.firstHigh)
  have wp : 0≤W N := by
    change 0≤slopeScale N*(slopeScale N*lam N)
    exact mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _)
      (mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (zero_le_one.trans geom.2.1))
  have id : slopeScale N*W N=log (N:ℝ) := ShortDescent.workIdentity N
    (zero_lt_one.trans_le geom.1) (zero_lt_one.trans_le geom.2.1)
  have logN : W N≤log (N:ℝ) := id ▸ le_mul_of_one_le_left wp (one_le_rpow geom.1 (by norm_num))
  have qN : q≤N := Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr prime.out.pos)
    (Nat.cast_pos.mpr n0)).mp (qLog.trans logN))
  have qj : q≤2^N.size := qN.trans (Nat.lt_size_self N).le
  have dj : n+2≤N.size := by
    rw [deg]
    exact (by omega : mainDegree N≤8*mainDegree N).trans sizes.2.1
  obtain ⟨flat,wide,_⟩ := width q prime.out.pos qY
  have wide' : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((σ:ℝ)/q)^2 := by
    rw [deg,show 1024*(mainDegree N:ℝ)+1024=1024*((mainDegree N:ℝ)+1) by ring]
    exact wide
  have bound := OriginalSignedRootTape.affineRoot N.size σ sizes.1 sizes.2.2.1 dj
    qj odd f s hs flat wide' T small
  have add := abs_sub_le (OriginalSignedRootTape.finiteMean N.size σ R T) μ 0
  simp only [sub_zero] at add
  have δ := error q prime.out.pos qj (exp (-(1538:ℝ)*H N)) le_rfl
  rw [show -(1538:ℝ)*H N= -(1538*H N) by ring] at δ
  have prod : (exp (-(1538*H N)))^2≤d*d' := by
    rw [pow_two]
    exact mul_le_mul dx dy (exp_pos _).le ((exp_pos _).le.trans dx)
  have charge := δ.trans (mul_le_mul_of_nonneg_right prod (rpow_nonneg (zero_le_one.trans geom.1) _))
  have err := bound.2.2
  change |OriginalSignedRootTape.finiteMean N.size σ R T-μ|≤16*(q:ℝ)*exp (-(N.size:ℝ)^10) at err
  refine ⟨bound.1,bound.2.1,?_⟩
  linarith only [add,signed,err,charge,mul_add (d*d') ((D N)^(-8*B N+E)) ((D N)^(-8*B N))]

private theorem addReserve {D B E : ℝ} (D2 : 2≤D) (E0 : 0≤E) :
    D^(-8*B+E)+D^(-8*B)≤D^(-8*B+(E+1)) := by
  have D1 := (by norm_num : (1:ℝ)≤2).trans D2
  have dp := zero_lt_one.trans_le D1
  have expPay := rpow_le_rpow_of_exponent_le D1 (show -8*B≤ -8*B+E by linarith only [E0])
  have p1 := mul_le_mul_of_nonneg_right D2 (rpow_nonneg dp.le (-8*B+E))
  have eq : D*D^(-8*B+E)=D^(-8*B+(E+1)) := by
    calc
      _=D^(1:ℝ)*D^(-8*B+E) := by rw [rpow_one]
      _=D^(1+(-8*B+E)) := (rpow_add dp _ _).symm
      _=_ := by congr 1;ring
  rw [eq] at p1
  linarith only [expPay,p1]

set_option maxRecDepth 16000 in
/-- Weighted signed covariance on the same completed affine-root
tape for the two first-internal field observations. -/
theorem finiteRootedPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (Cp : 0<C) (ωpos : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := childV N
    2<q → q≤childY N → V≤3*M/4 → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
    let f := fixed n Q r c e
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y M V Q r s → w∈childBox q y M V Q r s →
    v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    ∀ (P P' : ℕ) (weight weight' : ℕ→ℝ) (yP : cutoff N≤P) (yP' : cutoff N≤P')
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1)
      (wt' : ∀p∈CompleteBandMoment.band P',ω≤weight' p ∧ weight' p≤1),
    2*P≤childY N → 2*P'≤childY N →
    let a := radius N q Q r v
    let b := radius N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    let o' : Request (secondBits N) := .band P' ω weight' yP' ωpos wt'
    let d := ref o ⌊a⌋₊ h
    let d' := ref o' ⌊b⌋₊ h'
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let u := SinglePointResidual.read o h N (FifthChildSignedPair.bins N C) 2050 a (FifthChildSignedPair.mesh N C)
    let u' := SinglePointResidual.read o' h' N (FifthChildSignedPair.bins N C) 2050 b (FifthChildSignedPair.mesh N C)
    let T := fun x => u (value q Q r f v x)*u' (value q Q r f w x)
    let σ := ShortScorePhysicalWidth.sigma N
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    exp (-(1538*H N))≤d ∧ exp (-(1538*H N))≤d' ∧
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |OriginalSignedRootTape.finiteMean N.size σ R T|≤d*d'*(D N)^(-8*B N+(meshExponent C+1)) := by
  refine (((rootedPair rh grh C ω Cp ωpos).and finiteRootTransfer).and
    (Dtop.eventually_ge_atTop 2)).mono ?_
  rintro N ⟨⟨pair,fin⟩,D2⟩
  intro n q y Q r prime c e deg M V q2 qY VM hQ hr rough anchor digits bits f fan bin mon fd s hs
    v w hv hw ne gap P P' weight weight' yP yP' wt wt' Py Py' a b h h' o o' d d' R u u' T σ mass
  obtain ⟨floor,floor',small,bound⟩ := pair n q y Q r c e deg q2 qY VM hQ hr rough anchor
    digits bits fan bin mon fd s hs v w hv hw ne gap P P' weight weight' yP yP' wt wt' Py Py'
  obtain ⟨m1,m2,paid⟩ := fin n q Q r deg q2 qY f s hs T d d' (meshExponent C) small floor floor' bound
  have E0 : 0≤meshExponent C := by dsimp only [meshExponent];linarith only [Cp.le]
  exact ⟨floor,floor',m1,m2,paid.trans (mul_le_mul_of_nonneg_left (addReserve (B:=B N) D2 E0)
    (mul_nonneg ((exp_pos _).le.trans floor) ((exp_pos _).le.trans floor')))⟩

end FirstInternalWeightedMesh

#print axioms FirstInternalWeightedMesh.gaussianReserve
#print axioms FirstInternalWeightedMesh.absorbFixedExponent
#print axioms FirstInternalWeightedMesh.omissionReserve
#print axioms FirstInternalWeightedMesh.fittedTransfer
#print axioms FirstInternalWeightedMesh.completeMesh
#print axioms FirstInternalWeightedMesh.rootedPair
#print axioms FirstInternalWeightedMesh.finiteRootTransfer
#print axioms FirstInternalWeightedMesh.finiteRootedPair
