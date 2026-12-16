module

public import SinglePointResidual
public import SignedCellNormalization
public import UnitReferenceCeiling

@[expose] public section

/-! Astra 6.2. Equation (16) on the full reflected physical grid.
Every signed test is the same scalar function for every occurrence of
the point, with the actual finite score. No cell covariance or
concentration inequality is assumed. -/
noncomputable section
namespace SignedPhysicalPlane
open Filter Finset Real GaussianFibres GaussianSlice CoefficientPhaseLattice
open CoefficientRectangles CoefficientCellLaw BinaryCoefficientLaw PhysicalPointTest
open PhysicalCoefficientGrid PhysicalCoefficientLaw PhysicalCellCover PhysicalSignedPartition
open PhysicalArithmeticRectangle SignedCellTransport PhysicalCommonContent PositiveRetainedRectangle PhysicalGeometricCells
open SignedPhysicalScore ScheduledSignedWindow SinglePointResidual
open scoped BigOperators Classical Topology

structure Prepared {k h K e : ℕ} (w : Window k) (kp : 0<k) (o : Request e)
    (N : ℕ) (Y A J V ρ v T vr u₀ R δ S : ℝ) (P₀ X : ℕ) where
  u : ℝ
  c : Cell w h K e
  same : c.ask=o
  lower : u₀≤u
  sizes : Parameters c N u Y A J V ρ v T P₀
  reference : RadialReferenceCharge.admitted o vr (log ((X:ℝ)/c.x)) S X c.x h
  narrow : spread w≤δ
  bounded : |coordStart kp w|+δ≤R

def bound {e : ℕ} (o : Request e) (N X h : ℕ) (C V S : ℝ) :=
  SignedCellNormalization.envelope C V (IntegerInputScales.D N)*((h.size:ℝ)*(exp (4+S)*ref o X h))

/-- The printed geometric grid stops just above the inner cutoff. The floor
does not reduce the bottom cell below the width required for its phases. -/
theorem retainedGridExact (m : ℕ) (X r b : ℝ) (bp : 0<b) (rp : 0<r) (r1 : r≤1)
    (upper : (1+r)*b≤X) (space : 4≤r*b) (period : 8*(m:ℝ)≤r*b) :
    ∃ G : Grid m, G.X=X ∧ G.r=r ∧ 0<G.J ∧ (node G.X G.r G.J:ℝ)≤2*b ∧
      b≤level X r G.J ∧ level X r (G.J+1)<b ∧
      ∀i : Slot G,
        b/2≤(node G.X G.r (i.1.val+1):ℝ) ∧
        0<(chart G i).len ∧
        r/2≤((chart G i).len:ℝ)/node G.X G.r (i.1.val+1) ∧
        ((chart G i).len:ℝ)/node G.X G.r (i.1.val+1)≤2*r ∧
        ((chart G i).start:ℝ)≤X ∧ ((chart G i).len:ℝ)≤2*r*X := by
  have rb := mul_nonneg rp.le bp.le
  have top : b≤X := by nlinarith only [upper,rb]
  have xpos := bp.trans_le top
  obtain ⟨j,low,high⟩ := PhysicalGeometricCells.stop bp top rp
  have jp : 0<j := by
    by_contra h
    have j0 : j=0 := by omega
    exact (not_lt_of_ge upper) (by simpa only [j0,level,pow_zero,div_one] using high)
  have b4 : 4≤b := space.trans (mul_le_of_le_one_left bp.le r1)
  have cells (i : Fin j) :
      let x := node X r (i.val+1); let len := length X r i.val
      b/2≤(x:ℝ) ∧ 0<len ∧ r/2≤(len:ℝ)/x ∧ (len:ℝ)/x≤2*r ∧
      ((x+1:ℕ):ℝ)≤X ∧ (len:ℝ)≤2*r*X ∧ 2*m≤len := by
    intro x len
    have localLow := low.trans (down xpos.le rp (Nat.succ_le_of_lt i.isLt))
    have fine := space.trans (mul_le_mul_of_nonneg_left localLow rp.le)
    obtain ⟨xp,lp,ll,ul⟩ := width xpos.le rp r1 i.val fine
    have xlow : b/2≤(x:ℝ) := by
      have floor := Nat.lt_floor_add_one (level X r (i.val+1))
      change level X r (i.val+1)<(x:ℝ)+1 at floor
      linarith only [localLow,b4,floor]
    have dl := (le_div_iff₀ (Nat.cast_pos.mpr xp)).1 ll
    have dl' := (div_le_iff₀ (Nat.cast_pos.mpr xp)).1 ul
    have floors : node X r i.val=x+len :=
      (Nat.add_sub_of_le (Nat.floor_mono (down xpos.le rp (Nat.le_succ i.val)))).symm
    have edge : (node X r i.val:ℝ)≤X := by
      have base := down xpos.le rp (Nat.zero_le i.val)
      have pos := bp.le.trans localLow
      have pos' : 0≤level X r i.val := pos.trans (down xpos.le rp (Nat.le_succ i.val))
      exact (Nat.floor_le pos').trans (by simpa only [level,pow_zero,div_one] using base)
    have start : ((x+1:ℕ):ℝ)≤X := (Nat.cast_le.mpr (by omega : x+1≤node X r i.val)).trans edge
    have ltop := dl'.trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (by omega : x≤x+1)).trans start) (by positivity : 0≤2*r))
    have wide : (2:ℝ)*(m:ℝ)≤len := by
      have aux := mul_le_mul_of_nonneg_left xlow (half_pos rp).le
      nlinarith only [dl,aux,period]
    exact ⟨xlow,lp,ll,ul,start,ltop,by exact_mod_cast wide⟩
  let G : Grid m := ⟨X,r,j,xpos.le,rp,fun i => (cells i).2.2.2.2.2.2⟩
  have next : level X r (j+1)<b := by
    rw [PhysicalGeometricCells.edge (X:=X) rp j] at high
    exact (mul_lt_mul_iff_right₀ (by linarith only [rp] : 0<1+r)).mp high
  refine ⟨G,rfl,rfl,jp,?_,low,next,?_⟩
  · exact (Nat.floor_le (bp.le.trans low)).trans
      (high.le.trans (by nlinarith only [mul_le_mul_of_nonneg_right r1 bp.le]))
  · intro i
    exact ⟨(cells i.1).1,(cells i.1).2.1,(cells i.1).2.2.1,
      (cells i.1).2.2.2.1,(cells i.1).2.2.2.2.1,(cells i.1).2.2.2.2.2.1⟩

theorem retainedGrid (m : ℕ) (X r b : ℝ) (bp : 0<b) (rp : 0<r) (r1 : r≤1)
    (upper : (1+r)*b≤X) (space : 4≤r*b) (period : 8*(m:ℝ)≤r*b) :
    ∃ G : Grid m, G.X=X ∧ G.r=r ∧ 0<G.J ∧ (node G.X G.r G.J:ℝ)≤2*b ∧
      ∀i : Slot G,
        b/2≤(node G.X G.r (i.1.val+1):ℝ) ∧
        0<(chart G i).len ∧
        r/2≤((chart G i).len:ℝ)/node G.X G.r (i.1.val+1) ∧
        ((chart G i).len:ℝ)/node G.X G.r (i.1.val+1)≤2*r ∧
        ((chart G i).start:ℝ)≤X ∧ ((chart G i).len:ℝ)≤2*r*X := by
  obtain ⟨G,gX,gr,jp,inner,_,_,cell⟩ := retainedGridExact m X r b bp rp r1 upper space period
  exact ⟨G,gX,gr,jp,inner,cell⟩

theorem fromRH (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A J V ρ : ℝ)
    (az : 0≤A) (jz : 0≤J) (vz : 0≤V) (ρz : 0≤ρ) :
    ∃v T vr u₀ C : ℝ,∃P₀ : ℕ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀(g : Geometry) (n : ℕ) (r : Root g n)
    (a : Input g n r) (form : FieldForm g n r a) (K e e' : ℕ) (kp : 0<K) (kd : K∣r.k.natAbs)
    (o : Request e) (o' : Request e') (G : Grid (a.h.natAbs*r.k.natAbs)) (G' : Grid (a.h'.natAbs*r.k.natAbs))
    (X₀ X₁ : ℕ) (Y Rcut Rosc δ L₁ L₂ S : ℝ),
    let kpos := Int.natAbs_pos.mpr (kNonzero g n r)
    let x := X g n r a (PhysicalPairOmission.zeroTag g n r)
    let y := PhysicalCoefficientGrid.Y g n r a (PhysicalPairOmission.zeroTag g n r)
    let τ := sinAngle g n
    let η := 2*(Real.pi*(10*Rosc*δ/τ^2))
    let q := (IntegerInputScales.D N)^(-8*IntegerInputScales.B N)
    let f := SinglePointResidual.read o a.h.natAbs N G.J ρ G.X G.r
    let f' := SinglePointResidual.read o' a.h'.natAbs N G'.J ρ G'.X G'.r
    let W := bound o N X₀ a.h.natAbs C V S;let W' := bound o' N X₁ a.h'.natAbs C V S
    0<X₀ → 0<X₁ → 0≤Rcut → 0≤Rosc → 0≤δ → 0≤L₁ → 0≤L₂ → η≤1/2 → η≤q →
    (node G.X G.r G.J:ℝ)≤L₁ → |x.center|+Rcut*x.width≤G.X →
    (node G'.X G'.r G'.J:ℝ)≤L₂ → |y.center|+Rcut*y.width≤G'.X →
    thetaError (1*x.width/x.step)≤1/2 → thetaError (τ*y.width/y.step)≤1/2 →
    thetaError (τ*x.width/x.step)≤1/2 → thetaError (1*y.width/y.step)≤1/2 →
    (∀i,Prepared (h:=a.h.natAbs) (K:=K) (leftWindow g n r a (chart G i)) kpos o N Y A J V ρ v T vr u₀ Rosc δ S P₀ X₀) →
    (∀j,Prepared (h:=a.h'.natAbs) (K:=K) (rightWindow g n r a (chart G' j)) kpos o' N Y A J V ρ v T vr u₀ Rosc δ S P₀ X₁) →
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r) (tests g n r a f f')|≤
      74*(W*W')*q+(64*GaussianSlice.tail Rcut+8*(x.step+2*L₁)/x.width+8*(y.step+2*L₂)/y.width)+((1+err g)^n/(1-err g)^n-1) := by
  obtain ⟨v,T,P₀,u₁,actual⟩ := ScheduledSignedWindow.fromRH rh grh A J V ρ az jz vz ρz
  obtain ⟨C,cz,rectangle⟩ := PhysicalArithmeticRectangle.actual grh
  obtain ⟨vr,compare⟩ := RadialReferenceCharge.actual rh
  refine ⟨v,T,vr,max 1 u₁,C,P₀,cz,?_⟩
  filter_upwards [actual,IntegerInputScales.schedule ρ] with N physical data
  intro g n r a form K e e' kp kd o o' G G' X₀ X₁ Y Rcut Rosc δ L₁ L₂ S kpos x y τ η q f f' W W' Xp Xp' cut0 osc0 δz L1 L2 half angular xl xu yl yu ax ay bx by₀ left right
  have D1 : 1≤IntegerInputScales.D N := (by norm_num : (1:ℝ)≤8000000).trans data.1
  have B1 := data.2.2.2.2.1
  have Hz : 0≤IntegerInputScales.H N := (pow_nonneg (by linarith only [data.2.1] : 0≤IntegerInputScales.L N) 16).trans data.2.2.2.2.2.2.1
  have pz : 0≤SignedCellNormalization.envelope C V (IntegerInputScales.D N) := by unfold SignedCellNormalization.envelope;positivity
  have qz : 0≤q := rpow_nonneg (zero_le_one.trans D1) _
  have ηz : 0≤η := by dsimp only [η];positivity
  have hpos := Int.natAbs_pos.mpr a.hpos.ne'
  have hpos' := Int.natAbs_pos.mpr a.h'pos.ne'
  have parts {h e X : ℕ} {w : Window r.k.natAbs} {o : Request e} (hp : 0<h) (xp : 0<X)
      (s : Prepared (h:=h) (K:=K) w kpos o N Y A J V ρ v T vr (max 1 u₁) Rosc δ S P₀ X) :
      ∃b : Bounds w h K (2^e), b.residual=actualResidual s.c N ρ ∧
      0≤correctedRef o h s.c.x ∧ 0≤b.eps ∧ b.eps<1 ∧
      b.energy≤(bound o N X h C V S)^2*q ∧ 0≤b.error C ∧ b.error C≤bound o N X h C V S*q ∧
      b.peak≤bound o N X h C V S ∧ 0≤b.absolute C ∧ b.absolute C≤bound o N X h C V S := by
    obtain ⟨p⟩ := physical s.u Y r.k.natAbs h K e w s.c ((le_max_right _ _).trans s.lower) kpos hp kp s.sizes
    have cert := SignedCellNormalization.budgets p cz vz ρz Hz B1 D1 ((le_max_left _ _).trans s.lower) s.sizes.upperIndex
    obtain ⟨low,_,_,en,err0,err,peak,aw0,aw⟩ := cert
    have refUpper := UnitReferenceCeiling.reference s.c.ask h s.c.x hp (fun j hj =>
      lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (s.sizes.parents j hj).2.2.2.1)
    have radial := compare e X s.c.x h o S s.sizes.size xp s.c.positive s.reference
    rw [s.same] at refUpper low en err peak aw
    have Wle := mul_le_mul_of_nonneg_left (refUpper.2.trans (mul_le_mul_of_nonneg_left radial (Nat.cast_nonneg h.size))) pz
    refine ⟨p.b,p.residual,refUpper.1,p.epsPos,p.epsSmall,?_,err0,?_,peak.trans Wle,aw0,aw.trans Wle⟩
    · exact en.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ low Wle 2) qz)
    · exact err.trans (mul_le_mul_of_nonneg_right Wle qz)
  have ls (i) := parts hpos Xp (left i)
  have rs (j) := parts hpos' Xp' (right j)
  have eqx (i : Slot G) : (left i).c.x=node G.X G.r (i.1.val+1) := by
    have h := (left i).c.start;change node G.X G.r (i.1.val+1)+1=_+1 at h;omega
  have eqy (i : Slot G') : (right i).c.x=node G'.X G'.r (i.1.val+1) := by
    have h := (right i).c.start;change node G'.X G'.r (i.1.val+1)+1=_+1 at h;omega
  have lf : ∀i : Fin G.J,0≤correctedRef o a.h.natAbs (node G.X G.r (i.val+1)) := by
    intro i;let s : Slot G := (i,true)
    obtain ⟨_,_,pos,_⟩ := ls s;exact eqx s ▸ pos
  have rf : ∀i : Fin G'.J,0≤correctedRef o' a.h'.natAbs (node G'.X G'.r (i.val+1)) := by
    intro i;let s : Slot G' := (i,true)
    obtain ⟨_,_,pos,_⟩ := rs s;exact eqy s ▸ pos
  let I := Slot G×Slot G'
  have wg {t : ℕ} (o : Request t) (X h : ℕ) : 0≤bound o N X h C V S := by
    have z := refNonneg o X h;unfold bound;positivity
  have Wz := wg o X₀ a.h.natAbs
  have Wz' := wg o' X₁ a.h'.natAbs
  have geo := plane G G' x y Rcut L₁ L₂ xl xu yl yu
  apply integrate g n r a (univ : Finset I) (fun i => chart G i.1) (fun i => chart G' i.2) f f'
    (SinglePointResidual.unit _ _ _ _ _ _ _ lf) (SinglePointResidual.unit _ _ _ _ _ _ _ rf)
    (fun i _ j _ neq => geo.1 i j neq) cut0 L1 L2 (by change 0≤74*(W*W')*q;positivity)
  · intro z z' hz hz';obtain ⟨i,hit⟩ := geo.2 z z' hz hz';exact ⟨i,mem_univ _,hit⟩
  · exact ax
  · exact ay
  · exact bx
  · exact by₀
  intro i _
  obtain ⟨b,br,_,eb,sb,be,be0,bu,bm,_,ba⟩ := ls i.1
  obtain ⟨d,dr,_,ed,sd,de,de0,du,dm,da0,da⟩ := rs i.2
  let l := chart G i.1;let t := chart G' i.2
  let xw := leftWindow g n r a l;let yw := rightWindow g n r a t
  have q1 : q≤1 := rpow_le_one_of_one_le_of_nonpos D1 (by linarith only [B1])
  have price := PhysicalRectangleBudget.normalized Wz Wz' qz q1 ηz half angular be de be0 de0 bm dm bu du da0 ba da
  have rectangle_bound := rectangle g n r a form K (2^e) (2^e') kp kd l t b d Rosc δ eb sb ed sd
    (by linarith only [half] : η<1) (left i.1).narrow (right i.2).narrow (left i.1).bounded (right i.2).bounded
  let F := PhysicalSignedCell.F xw yw f f'
  let H := ground g n r a l t
  let W₀ := weight g n r a
  have eq : (∑p∈H,PhysicalSignedCell.G xw yw (corr g n) τ p*F p)=
      ∑p∈H,W₀ p*tests g n r a b.residual d.residual (point g n r p) := by
    apply sum_congr rfl;intro p ph
    have ranges := PhysicalPairResidual.inIntervals kpos xw yw ph
    have m := matched g n r a l t b.residual d.residual p
    rw [m.1,←m.2]
    congr 1
    dsimp only [F,PhysicalSignedCell.F]
    have xx := SinglePointResidual.range (left i.1).c o N ρ G i.1 (left i.1).same rfl rfl _ ranges.1
    have yy := SinglePointResidual.range (right i.2).c o' N ρ G' i.2 (right i.2).same rfl rfl _ ranges.2
    rw [br,dr];exact congrArg₂ (·*·) xx yy
  have total := sum_congr (s₁:=H) rfl (fun p (_ : p∈H) => (matched g n r a l t b.residual d.residual p).1)
  change |∑p∈H,PhysicalSignedCell.G xw yw (corr g n) τ p*F p|≤74*(W*W')*q*_
  rw [eq,total]
  exact rectangle_bound.trans (mul_le_mul_of_nonneg_right price (sum_nonneg (fun p _ => (exp_pos _).le)))

end SignedPhysicalPlane
#print axioms SignedPhysicalPlane.retainedGrid
#print axioms SignedPhysicalPlane.retainedGridExact
#print axioms SignedPhysicalPlane.fromRH
