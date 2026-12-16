module

public import FifthRetainedPair
public import FifthMeshCover

@[expose] public section

/-! Astra 6.2. The whole signed radius partition for two separated
points of the fifth source on the original conditioned coefficient law. -/
noncomputable section
namespace FifthSeparatedPair
open Filter Real Finset IntegerInputScales FifthWindowCase FifthRetainedPair
open SignedCellTransport CoefficientCellLaw BinaryCoefficientLaw PhysicalCoefficientGrid CoefficientPhaseLattice CoefficientRectangles
open scoped Topology BigOperators Classical

private theorem posCast (z : ℤ) (zp : 0<z) : (z.natAbs:ℝ)=(z:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr zp : (0:ℝ)<z)]

theorem extent (N n : ℕ) (g : Geometry) (q h b : ℤ) (s : ℝ) (qp : 0<q) (hp : 0<h) (bp : 0<b)
    (degree : n+2=mainDegree N) (sigma : g.σ=(ShortScorePhysicalWidth.sigma N:ℝ)) :
    ShortScorePhysicalWidth.outer N q.natAbs h.natAbs b.natAbs s=
      8*(N.size:ℝ)^11*((h:ℝ)*width g n b s/(q:ℝ)) := by
  have power : mainDegree N-1=n+1 := by omega
  dsimp only [ShortScorePhysicalWidth.outer,width]
  rw [posCast q qp,posCast h hp,posCast b bp,power,←degree,sigma]
  ring

set_option maxHeartbeats 2200000 in
theorem wholeMesh (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), n+2=mainDegree N →
    g.width=(parentV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (parentV N:ℝ)/2≤(g.b:ℝ) → (parentV N:ℝ)/2≤(g.B:ℝ) →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let s := (g.a:ℝ)/g.b
    let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n r
    let ax := X g n r a j
    let ay := Y g n r a j
    let A := FifthRadialDensity.outerWidth N ax.width
    let B := FifthRadialDensity.outerWidth N ay.width
    |ax.center|≤A/2 → |ay.center|≤B/2 →
    let f := tests g n r a (residual N a.h.natAbs A C) (residual N a.h'.natAbs B C)
    let omitted := PhysicalPairOmission.outside g n r a (N.size:ℝ)
        (FifthRadialDensity.lowRadius N C ax.width) (FifthRadialDensity.lowRadius N C ay.width)
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g) (allowed g n r) f|
       ≤ FifthRadialDensity.ρ N ⌊A⌋₊*FifthRadialDensity.ρ N ⌊B⌋₊*exp (-(78*ShortDescent.rate N))+
         PhysicalGaussianTails.odds (weight g n r a) omitted+exp (-(FifthRadialDensity.stripDebt N+H N))/16 := by
  filter_upwards [underOriginalGaussian rh grh C Cp,allWidths C Cp,meshCell C Cp,
    FifthFittedRectangle.meshRoom C Cp,gaussianDebts,eventually_gt_atTop (0:ℕ)] with N joint wide cell room prices np
  intro g n r a form degree box sigma unit₁ unit₂ strip₁ strip₂ height₁ height₂ s t s0 s1 t0 t1 gap j ax ay A B center₁ center₂ f omitted
  let q := r.q.natAbs
  let k := r.k.natAbs
  have qp := Int.natAbs_pos.mpr r.qpos.ne'
  have hp := Int.natAbs_pos.mpr a.hpos.ne'
  have hp' := Int.natAbs_pos.mpr a.h'pos.ne'
  have kp := Int.natAbs_pos.mpr (kNonzero g n r)
  have dd := ShortScorePhysicalWidth.determinantBound N n g r box
  have y1 : 1≤childY N := Nat.one_le_pow _ _ (by decide)
  have scale := Nat.mul_le_mul_right ((parentV N)^2) (Nat.mul_le_mul_left 2 y1)
  have det : q*k≤2*childY N*(parentV N)^2 := dd.trans (by simpa only [Nat.mul_one] using scale)
  have lo₁ : (parentV N:ℝ)/2≤g.b.natAbs := by rw [posCast g.b a.bpos];exact strip₁
  have lo₂ : (parentV N:ℝ)/2≤g.B.natAbs := by rw [posCast g.B a.Bpos];exact strip₂
  have ub₁ : g.b.natAbs≤parentV N := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤parentV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bb)
  have ub₂ : g.B.natAbs≤parentV N := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤parentV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bB)
  have e₁ : ShortScorePhysicalWidth.outer N q a.h.natAbs g.b.natAbs s=A :=
    extent N n g r.q a.h g.b s r.qpos a.hpos a.bpos degree sigma
  have e₂ : ShortScorePhysicalWidth.outer N q a.h'.natAbs g.B.natAbs t=B :=
    extent N n g r.q a.h' g.B t r.qpos a.h'pos a.Bpos degree sigma
  have sizePos : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Ap : 0<A := mul_pos (mul_pos (by norm_num) (pow_pos sizePos 11)) ax.wp
  have Bp : 0<B := mul_pos (mul_pos (by norm_num) (pow_pos sizePos 11)) ay.wp
  have yp : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le y1)
  have sU := s1.trans (show (11/12:ℝ)≤1 by norm_num)
  have tU := t1.trans (show (11/12:ℝ)≤1 by norm_num)
  have w₁ := wide q _ _ k s qp hp kp lo₁ ub₁ det s0 sU height₁
  have w₂ := wide q _ _ k t qp hp' kp lo₂ ub₂ det t0 tU height₂
  dsimp only at w₁ w₂
  rw [e₁] at w₁
  rw [e₂] at w₂
  let L : FifthMeshCover.Mesh (a.h.natAbs*k) := ⟨A,childY N,C,eta N,Ap.le,yp,room.1,room.2.1,room.2.2,fun i => w₁ i i.isLt⟩
  let V : FifthMeshCover.Mesh (a.h'.natAbs*k) := ⟨B,childY N,C,eta N,Bp.le,yp,room.1,room.2.1,room.2.2,fun i => w₂ i i.isLt⟩
  let ι := L.Slot×V.Slot
  let I := fun z : ι => L.chart z.1
  let J := fun z : ι => V.chart z.2
  have lcell := cell q _ _ k s qp hp kp lo₁ ub₁ det s0 sU height₁
  have rcell := cell q _ _ k t qp hp' kp lo₂ ub₂ det t0 tU height₂
  dsimp only at lcell rcell
  rw [e₁] at lcell
  rw [e₂] at rcell
  let left (i : ι) := Classical.choice (lcell i.1.1 i.1.1.isLt (leftWindow g n r a (I i)) rfl rfl rfl)
  let right (i : ι) := Classical.choice (rcell i.2.1 i.2.1.isLt (rightWindow g n r a (J i)) rfl rfl rfl)
  have sizes (i : ι) (_ : i∈(univ : Finset ι)) :
      A=8*(N.size:ℝ)^11*(leftWindow g n r a (I i)).width ∧ |(leftWindow g n r a (I i)).center|≤A ∧
      B=8*(N.size:ℝ)^11*(rightWindow g n r a (J i)).width ∧ |(rightWindow g n r a (J i)).center|≤B :=
    ⟨rfl,center₁.trans (half_le_self Ap.le),rfl,center₂.trans (half_le_self Bp.le)⟩
  have dis : Set.PairwiseDisjoint (Set.univ : Set ι)
      (fun i => PhysicalCellCover.ground g n r a (I i) (J i)) := by
    change Set.PairwiseDisjoint (Set.univ : Set (L.Slot × V.Slot)) (FifthMeshCover.rectangle g n r a L V)
    exact FifthMeshCover.groundDisjoint g n r a L V
  have actual := joint ι g n r a form box.le unit₁ unit₂ (by rwa [abs_of_nonneg s0]) (by rwa [abs_of_nonneg t0])
    gap A B Ap Bp univ I J left right sizes (by simpa only [coe_univ] using dis)
  let w := weight g n r a
  let Z := FifthMeshCover.rectangles g n r a L V
  let outside := (∑'p : {p // p∉Z},w p.val)/(∑'p,w p)
  have k1 : (1:ℝ)≤N.size := by exact_mod_cast (Nat.size_pos.mpr np)
  have grow := pow_le_pow_right₀ k1 (by norm_num : 1≤11)
  rw [pow_one] at grow
  have radius (z : ℝ) (zp : 0≤z) : (N.size:ℝ)*z≤8*(N.size:ℝ)^11*z/2 := by
    have m := mul_le_mul_of_nonneg_right grow zp
    have b := mul_nonneg (pow_nonneg (Nat.cast_nonneg N.size : (0:ℝ)≤N.size) 11) zp
    linarith only [m,b]
  have cheap (z : ℝ) (zp : 0≤z) : z/(childY N:ℝ)^C≤2*z/(childY N:ℝ)^C := by
    apply div_le_div_of_nonneg_right _ (rpow_nonneg yp.le C)
    linarith only [zp]
  have ws := PhysicalCoefficientLaw.facts g n r a
  have covers (p : Tags g n r) (no : p∉Z) : p∈omitted :=
    FifthMeshCover.outsideOfMissing g n r a L V p center₁ (radius _ ax.wp.le) center₂ (radius _ ay.wp.le)
      (cheap A Ap.le) (cheap B Bp.le) no
  have charge := PhysicalPairOmission.complement w (fun _ => (exp_pos _).le) ws.1 ws.2 Z omitted covers
    (le_refl (PhysicalGaussianTails.odds w omitted))
  have comp : outside≤PhysicalGaussianTails.odds w omitted := (div_le_iff₀ ws.2).mpr charge
  have tilt := (prices g n degree box sigma).2
  exact actual.trans (add_le_add (add_le_add_right comp _) tilt)

theorem anchorFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀(q h b k : ℕ) (t : ℝ),0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b → b≤parentV N →
    q*k≤2*childY N*(parentV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    exp (-(2048*H N))≤FifthRadialDensity.ρ N ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊ := by
  filter_upwards [ShortScorePhysicalWidth.fittedCells 0 1 le_rfl zero_lt_one,ShortDescent.fifthDensityFloor rh]
    with N cells floor
  intro q h b k t qp hp kp strip box det t0 t1 height
  let X := ShortScorePhysicalWidth.outer N q h b t
  let r := exp (-(ShortDescent.meshCost N))
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have lo : X/(2*(childY N:ℝ)^(0:ℝ))≤X := by rw [rpow_zero,mul_one];linarith only [X0]
  have rs : r/3≤r := by linarith only [(exp_pos (-(ShortDescent.meshCost N))).le]
  obtain ⟨xp,_,xl,xh,_⟩ := cells q h b k t X r qp hp kp strip box det t0 t1
    (ShortScorePhysicalWidth.fieldStrip N h height) lo le_rfl rs le_rfl
  exact floor _ xp xl xh

theorem absorbOmitted {x y h R : ℝ} (h0 : 0≤h) (R1 : 1≤R) (dx : exp (-(2048*h))≤x) (dy : exp (-(2048*h))≤y) :
    let debt := 4096*h+80*R+h
    x*y*exp (-(78*R))+(exp (-debt)/2+exp (-debt))+exp (-debt)/16≤x*y*exp (-(77*R)) := by
  intro debt
  have yn := (exp_pos _).le.trans dy
  have prod := mul_le_mul dx dy (exp_pos _).le ((exp_pos _).le.trans dx)
  rw [←exp_add,show -(2048*h)+ -(2048*h)= -(4096*h) by ring] at prod
  have pay : exp (-debt)≤x*y*exp (-(80*R)) := by
    have e := exp_le_exp.mpr (show -debt≤ -(4096*h)+ -(80*R) by dsimp only [debt];linarith only [h0])
    rw [exp_add] at e
    exact e.trans (mul_le_mul_of_nonneg_right prod (exp_pos _).le)
  have squeeze (j k : ℝ) (gap : 1≤(j-k)*R) :
      2*exp (-(j*R))≤exp (-(k*R)) := by
    have e : 2≤exp ((j-k)*R) := by linarith only [gap,add_one_le_exp ((j-k)*R)]
    exact (mul_le_mul_of_nonneg_right e (exp_pos (-(j*R))).le).trans_eq (by rw [←exp_add];congr 1;ring)
  have xy := mul_nonneg ((exp_pos _).le.trans dx) yn
  have e₁ := mul_le_mul_of_nonneg_left (squeeze 80 78 (by linarith only [R1])) xy
  have e₂ := mul_le_mul_of_nonneg_left (squeeze 78 77 (by linarith only [R1])) xy
  linarith only [pay,e₁,e₂,(exp_pos (-debt)).le]

set_option maxHeartbeats 1600000 in
/-- The entire original coefficient expectation at separated slopes on the fifth source. -/
theorem separated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), n+2=mainDegree N →
    g.width=(parentV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (parentV N:ℝ)/2≤(g.b:ℝ) → (parentV N:ℝ)/2≤(g.B:ℝ) →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let s := (g.a:ℝ)/g.b
    let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n r
    let ax := X g n r a j
    let ay := Y g n r a j
    let A := FifthRadialDensity.outerWidth N ax.width
    let B := FifthRadialDensity.outerWidth N ay.width
    |ax.center|≤A/2 → |ay.center|≤B/2 →
    let f := tests g n r a (residual N a.h.natAbs A C) (residual N a.h'.natAbs B C)
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g) (allowed g n r) f|
       ≤ FifthRadialDensity.ρ N ⌊A⌋₊*FifthRadialDensity.ρ N ⌊B⌋₊*exp (-(77*ShortDescent.rate N)) := by
  filter_upwards [wholeMesh rh grh C Cp,FifthRadialDensity.actualFifthOmitted C Cp,gaussianDebts,
    anchorFloor rh,geometry] with N joint omitBound prices floor geo
  intro g n r a form degree box sigma unit₁ unit₂ strip₁ strip₂ ht₁ ht₂ s t s0 s1 t0 t1 gap j ax ay A B center₁ center₂ f
  have raw := joint g n r a form degree box sigma unit₁ unit₂ strip₁ strip₂ ht₁ ht₂ s0 s1 t0 t1 gap center₁ center₂
  have outside := omitBound g n r a degree box sigma strip₁ strip₂ s0 s1 t0 t1 ht₁ ht₂
  have far := (prices g n degree box sigma).1
  have q := Int.natAbs_pos.mpr r.qpos.ne'
  have k := Int.natAbs_pos.mpr (kNonzero g n r)
  have y1 : 1≤childY N := Nat.one_le_pow _ _ (by decide)
  have sc := Nat.mul_le_mul_right ((parentV N)^2) (Nat.mul_le_mul_left 2 y1)
  have det := (ShortScorePhysicalWidth.determinantBound N n g r box).trans (by simpa only [Nat.mul_one] using sc)
  have lo₁ : (parentV N:ℝ)/2≤g.b.natAbs := by rw [posCast g.b a.bpos];exact strip₁
  have lo₂ : (parentV N:ℝ)/2≤g.B.natAbs := by rw [posCast g.B a.Bpos];exact strip₂
  have ub₁ : g.b.natAbs≤parentV N := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤parentV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bb)
  have ub₂ : g.B.natAbs≤parentV N := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤parentV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bB)
  have xf := floor _ _ _ _ s q (Int.natAbs_pos.mpr a.hpos.ne') k lo₁ ub₁ det s0 (s1.trans (by norm_num)) ht₁
  have yf := floor _ _ _ _ t q (Int.natAbs_pos.mpr a.h'pos.ne') k lo₂ ub₂ det t0 (t1.trans (by norm_num)) ht₂
  rw [extent N n g r.q a.h g.b s r.qpos a.hpos a.bpos degree sigma] at xf
  rw [extent N n g r.q a.h' g.B t r.qpos a.h'pos a.Bpos degree sigma] at yf
  have h0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have R1 : 1≤ShortDescent.rate N := one_le_rpow geo.1 (by norm_num)
  have total := outside.trans (add_le_add_left far _)
  exact raw.trans ((add_le_add_left (add_le_add_right total _) _).trans (absorbOmitted h0 R1 xf yf))

end FifthSeparatedPair
#print axioms FifthSeparatedPair.wholeMesh


#print axioms FifthSeparatedPair.separated
