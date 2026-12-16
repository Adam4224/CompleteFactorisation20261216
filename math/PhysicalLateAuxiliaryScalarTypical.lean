module

public import PhysicalLateAuxiliarySignedPair
public import AuxiliaryScalarTypical

@[expose] public section

/-! Astra 6.2. Relative accuracy of each typical scalar projection with the limiting row's true mesh, height and child alphabet. -/
noncomputable section
namespace PhysicalLateAuxiliaryScalarTypical
open Filter Real Finset IntegerInputScales FifthIncoming
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open LateAuxiliarySchedule LateAuxiliaryWindow
open OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry OriginalScalarScoreTypical PhysicalGeometricCells PhysicalSignedPartition
open PhysicalPointTest SignedPhysicalScore FixedContentBand SignedCellTransport
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def proxy {e : ℕ} (idx N h : ℕ) (o : Request e) (X : ℝ) (m : ℕ) :=
  (test o).read m-PhysicalLateAuxiliarySignedPair.residual idx N h o X m

theorem arithmetic (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ} (late : 12≤ idx) {R : Row} (row : R∈table idx)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q h b : ℕ) (t : ℝ) (o : Mode (parentExp idx R N) (exponent idx R N) ω ω0),
    let V := widthAt idx R N
    let M := fieldHeight idx N
    0<q → q≤alphabet mainD 2048 N → 0<h → (M:ℝ)*(V:ℝ)/8≤h → h≤M*V →
    (V:ℝ)/2≤b → b≤V → 0≤t → t≤1 →
    let X := outer (du idx) N q h b t
    let d := ref o.ask ⌊X⌋₊ h
    (workScale N+rootScale N*levelY (exponent idx R N))/10≤
      15*log X-33*log (h:ℝ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) →
    ∀m : ℕ,¬OriginalMainScalarTypical.bad N h X m →
    |proxy idx N h o.ask X m-d|≤(D N)^(-(1/4:ℝ))*d := by
  obtain ⟨J,_J0,price⟩ := PhysicalLateAuxiliaryCalibration.parameters rh grh late row 256 100 ω (by norm_num) (by norm_num) ω0
  obtain ⟨T,_,scalar⟩ := OriginalScalarScoreTypical.cell rh (maxTilt 2048) J (by norm_num [maxTilt])
  filter_upwards [price 1 T 8 1,scalar,OriginalScalarShiftTypical.shifted rh,
    spectralGrid 2048 100 256 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    PhysicalLateAuxiliaryScaleBounds.actual late row,LateAuxiliaryWindow.atBox rh late row 256 1 zero_lt_one,
    geometry,IntegerInputScales.schedule 2,scaleTop.eventually_ge_atTop 2048,
    timeTop.eventually_ge_atTop 100] with N parameters scalar shifted grid scales anchors geo sched ax Hbig
  intro q h b t o V M qp qU hp hL hV bL bU t0 t1 X d direct m good
  let e' := exponent idx R N
  let Y := levelY e'
  let W := workScale N
  let a := rootScale N
  let y : ℕ := 2^e'
  let r := exp (-(printedMeshCost N 100 (fieldDegree idx N)))
  let B' := X/(y:ℝ)^(256:ℝ)
  let s := m.gcd (DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h)
  let δ := OriginalScalarScoreTypical.delta N
  let P := PhysicalProgressionMargin.parent (test o.ask)
  let debt := (W+a*Y)/640
  obtain ⟨Yl,Yu,d1,dU,pcap,_,_,_⟩ := scales
  let site : BoxSite idx R N := ⟨h,b,t,hp,hL,hV,bL,bU,t0,t1⟩
  have loc (p : ℕ) (pp : 0<p) (pc : p≤alphabet mainD 2048 N) (l : ℝ) (low : X/(2*(y:ℝ)^(256:ℝ))≤l) (high : l≤X) :=
    anchors q p qp qU pp pc site l (by simpa only [←alphabetEq] using! low) high
  have H0 : 0≤H N := (by norm_num : (0:ℝ)≤100).trans Hbig
  have Y1 : 1≤Y := by change (24/25:ℝ)*H N≤Y at Yl;linarith only [Yl,Hbig]
  have Yp : 0<Y := zero_lt_one.trans_le Y1
  have W0 : 0≤W := Yp.le.trans Yu
  have a0 : 0≤a := by linarith only [ax]
  have aY : 0≤a*Y := mul_nonneg a0 Yp.le
  have yP : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have X0 : 0≤X := by dsimp only [X,outer];positivity
  have bot : X/(2*(y:ℝ)^(256:ℝ))≤X := by
    apply div_le_self X0
    have yp : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    linarith only [one_le_rpow yp (show (0:ℝ)≤256 by norm_num)]
  have P1 : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have outerAnchor := loc 1 (by decide) P1 X bot le_rfl
  have Xp : 0<X := (Nat.cast_pos.mpr outerAnchor.1).trans_le (Nat.floor_le X0)
  have XL : (a/2)*Y≤log X := by
    have a2 : a/2≤ index e' ⌊X⌋₊ 1 := by linarith only [outerAnchor.2.2.1]
    have c := (le_div_iff₀ Yp).mp a2
    change (a/2)*Y≤log ((⌊X⌋₊:ℝ)/((1:ℕ):ℝ)) at c
    simp only [Nat.cast_one,div_one] at c
    exact c.trans (log_le_log (Nat.cast_pos.mpr outerAnchor.1) (Nat.floor_le X0))
  have Bp : 0<B' := div_pos Xp (rpow_pos_of_pos yP _)
  have Yprice : H N≤2048*levelY e' := by
    change H N≤2048*Y
    change (24/25:ℝ)*H N≤Y at Yl
    linarith only [Yl,Y1,H0]
  change (W+a*Y)/10≤15*log X-33*log (h:ℝ)-15*log (P:ℝ) at direct
  obtain ⟨rp,rh,⟨G⟩,trim⟩ := grid e' h P (fieldDegree idx N) X d1 dU hp o.spectralParent.1 Xp Yprice
    (by change (1/10:ℝ)*(W+a*Y)≤_;linarith only [direct])

  have JG : radialCount X r B'=G.grid.J := G.count
  have HL : (L N)^16≤H N := sched.2.2.2.2.2.2.1
  have cutSmall : (L N)^16≤256*Y := by
    change (24/25:ℝ)*H N≤Y at Yl
    linarith only [HL,Yl,H0]
  have low : B'≤X*exp (-(L N)^16) := by
    have ay : exp ((L N)^16)≤exp (256*log (y:ℝ)) := exp_le_exp.mpr cutSmall
    rw [←log_rpow yP,exp_log (rpow_pos_of_pos yP _)] at ay
    dsimp only [B']
    have e : X*exp (-(L N)^16)=X/exp ((L N)^16) := by rw [exp_neg,div_eq_mul_inv]
    rw [e]
    exact div_le_div_of_nonneg_left Xp.le (exp_pos _) ay
  have mhi : OriginalMainProxyRadial.threshold N X<(m:ℝ) :=
    lt_of_not_ge fun v => good (Or.inr (Or.inl v))
  have mout : (m:ℝ)≤X := le_of_not_gt fun v => good (Or.inr (Or.inr v))
  have mm : m≤node G.grid.X G.grid.r 0 := by
    rw [G.outer,node,level,pow_zero,div_one]
    exact Nat.le_floor mout
  have ml : node G.grid.X G.grid.r G.grid.J<m := by
    have q : (node G.grid.X G.grid.r G.grid.J:ℝ)≤OriginalMainProxyRadial.threshold N X := by
      change _≤4*X*exp (-(L N)^16)
      have u := mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ)≤2)
      have v := (mul_pos Xp (exp_pos (-(L N)^16))).le
      linarith only [G.inner,u,v]
    exact Nat.cast_lt.mp (q.trans_lt mhi)
  obtain ⟨i,ij,mi⟩ := (PhysicalGeometricCells.covers G.grid.xp G.grid.rp G.grid.J m).mpr ⟨ml,mm⟩
  let j : Slot G.grid := (⟨i,ij⟩,true)
  let x := node G.grid.X G.grid.r (i+1)
  let len := (chart G.grid j).len
  obtain ⟨xp,lp,_,_,_,xLen⟩ := chartBounds G j Bp rp
  have xL : B'/2≤(x:ℝ) := (G.cell j).1
  have xU : (x:ℝ)≤X := (Nat.cast_le.mpr (Nat.le_add_right x len)).trans xLen
  have xmin : X/(2*(y:ℝ)^(256:ℝ))≤(x:ℝ) := by
    rw [mul_comm (2:ℝ),←div_div]
    exact xL
  have nearCut : 1≤X*exp (-(L N)^16) := by
    apply (log_le_log_iff zero_lt_one (mul_pos Xp (exp_pos _))).mp
    rw [log_one,log_mul Xp.ne' (exp_pos _).ne',log_exp]
    have ab := mul_le_mul_of_nonneg_right ax Yp.le
    change (2048:ℝ)*Y≤a*Y at ab
    change (24/25:ℝ)*H N≤Y at Yl
    linarith only [XL,ab,HL,Yl,Y1]
  have near' : X*exp (-(L N)^16)≤(x:ℝ) := by
    by_contra! below
    have nn := down G.grid.xp G.grid.rp (Nat.le_succ i)
    have d0 : 0≤level G.grid.X G.grid.r (i+1) := div_nonneg G.grid.xp
      (pow_nonneg (add_nonneg (by norm_num) G.grid.rp.le) _)
    have mU : (m:ℝ)≤level G.grid.X G.grid.r i :=
      (Nat.cast_le.mpr (mem_Ioc.mp mi).2).trans (Nat.floor_le (d0.trans nn))
    rw [PhysicalGeometricCells.edge G.grid.rp i] at mU
    have dust := Nat.lt_floor_add_one (level G.grid.X G.grid.r (i+1))
    change level G.grid.X G.grid.r (i+1)<(x:ℝ)+1 at dust
    have a := mul_le_mul_of_nonneg_left dust.le (by linarith only [G.grid.rp] : 0≤1+G.grid.r)
    have hh : G.grid.r≤1 := by rw [G.step];exact rh.trans (by norm_num)
    have b := mul_le_mul_of_nonneg_right (show 1+G.grid.r≤2 by linarith only [hh])
      (show 0≤(x:ℝ)+1 by positivity)
    have lim := mU.trans (a.trans b)
    change 4*X*exp (-(L N)^16)<(m:ℝ) at mhi
    linarith only [mhi,lim,nearCut,below]
  let window : Window 1 := ⟨fun _ => 1,h,hp,(chart G.grid j).start,len,G.grid.wide j.1,1,by decide,0,1,by norm_num⟩
  have unit (j : Fin 1) : h.Coprime (window.residue j) := by
    change h.Coprime (((1 * 1 : ℤ) : ZMod h).val)
    rw [one_mul,Int.cast_one,ZMod.val_one_eq_one_mod]
    by_cases ho : h=1
    · subst h;exact Nat.coprime_one_left _
    · rw [Nat.mod_eq_of_lt (show 1<h by omega)]
      exact Nat.coprime_one_right _
  have tr :
      32*debt+32*(log X-(log (r*B')-log 4))≤15*log X-33*log (h:ℝ)-15*log (P:ℝ) := by
    change 32*((1/10:ℝ)/64*(W+a*Y))+32*(log X-(log (r*B')-log 4))≤_ at trim
    have id : (1/10:ℝ)/64*(W+a*Y)=debt := by dsimp only [debt];ring
    simpa only [id] using trim
  obtain ⟨c,co,cd,cx⟩ := phaseCell (k:=1) (h:=h) (K:=1) (e:=e') (w:=window) G j Bp rp
    rfl rfl rfl (Nat.mul_one _).symm 1 rfl (Nat.coprime_one_right h)
    (fun p pp pd => (pp.not_dvd_one pd).elim) unit o.ask debt tr
  change c.x=x at cx
  have lx : c.x=⌊(x:ℝ)⌋₊ := cx.trans (Nat.floor_natCast x).symm
  have long := OriginalUniformCellGeometry.scalarWidth G Bp rp hp W0 aY direct tr j
  have wlo : r/4≤(window.len:ℝ)/c.x := by
    rw [cx]
    exact (by linarith only [rp] : r/4≤r/2).trans (G.cell j).2.2.1
  have whi : (window.len:ℝ)/c.x≤2*r := by rw [cx];exact (G.cell j).2.2.2.1
  have debtL : W/2048≤c.debt := by rw [cd];dsimp only [debt];linarith only [W0,aY]
  have Kcap : 1≤2*V^2 := by
    have z : 0<V^2 := Nat.pow_pos (Nat.pow_pos (by decide)); omega
  have got := parameters q h b 1 1 t (x:ℝ) window o c qp qU hp hL hV bL bU t0 t1
    (by decide) Kcap co lx (by simpa only [←alphabetEq] using xmin) xU wlo whi long debtL
  let u := index e' c.x o.edge
  obtain ⟨_,u8,⟨pars⟩⟩ := got
  have ztilt := loc o.edge o.edgeBounds.1 (o.edgeBounds.2.trans pcap) (x:ℝ) xmin xU
  rw [Nat.floor_natCast] at ztilt
  have uf : a≤10*u := by dsimp only [u];rw [cx];linarith only [ztilt.2.2.1,a0]

  have sg : s≤smallScore N := le_of_not_gt fun v => good (Or.inl v)
  have sq : s∣DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h := Nat.gcd_dvd_right _ _
  have score := scalar u Y (power 2048) 1 1 h 1 e' window c (by decide) hp u8 uf pars s sq sg
  dsimp only at score
  rw [co,cx] at score
  have cell_mem : m∈block X r i := by simpa only [G.outer,G.step] using mi
  have val : proxy idx N h o.ask X m=
      PhysicalSignedPhase.proxy (test o.ask) x window.len h (IntegerPhaseDenominator.z N)
        (IntegerPhaseDenominator.U N 2) (correctedRef o.ask h x) s := by
    change (test o.ask).read m-SinglePointResidual.read o.ask h N (radialCount X r B') 2 X r m=_
    rw [JG,SinglePointResidual.onBlock o.ask h N G.grid.J 2 X r Xp.le rp m ⟨i,ij⟩ cell_mem]
    dsimp only [SinglePointResidual.atRadius,PhysicalPhaseBudget.residual]
    show (test o.ask).read m-((test o.ask).read m-_) = _
    rw [sub_sub_cancel]
    simp only [x,window,len,chart,G.outer,G.step,j,r,s]
  have closeLocal : |proxy idx N h o.ask X m-ref o.ask x h|≤δ*ref o.ask x h := by
    rw [val]
    exact score
  let Z := ⌊X⌋₊
  have xZ : x≤Z := Nat.le_floor xU
  have logCap : log ((Z:ℝ)/x)≤(L N)^16 := by
    have x0 : 0<(x:ℝ) := Nat.cast_pos.mpr xp
    apply (log_le_iff_le_exp (div_pos (Nat.cast_pos.mpr (xp.trans_le xZ)) x0)).mpr
    apply (div_le_iff₀ x0).mpr
    apply (Nat.floor_le Xp.le).trans
    rw [mul_comm,←div_le_iff₀ (exp_pos ((L N)^16)),div_eq_mul_inv,←exp_neg]
    exact near'
  have each (p : ℕ) (pj : p∈parents o.ask h) :
      |dens e' x p-dens e' Z p|≤δ*dens e' Z p := by
    obtain ⟨pp,pU⟩ := o.parentBounds pj
    have zLower : X/(2*(y:ℝ)^(256:ℝ))≤X := xmin.trans xU
    have au := loc p pp (pU.trans pcap) X zLower le_rfl
    have al := loc p pp (pU.trans pcap) (x:ℝ) xmin xU

    rw [Nat.floor_natCast] at al
    have uU : index e' Z p≤20*a := au.2.2.2.1.trans (by linarith only [a0])
    have uL : a≤20*index e' Z p := by
      have b := au.2.2.1
      change a≤2*index e' Z p at b
      linarith only [b,a0]
    have YL : H N≤20*levelY e' := by
      change (24/25:ℝ)*H N≤Y at Yl
      change H N≤20*Y
      linarith only [Yl,H0]
    have YU : levelY e'≤20*workScale N := Yu.trans (by linarith only [W0])
    exact shifted e' Z x p xp xZ pp uL uU YL YU logCap
      ((exp_pos _).trans_le al.2.2.2.2) ((exp_pos _).trans_le au.2.2.2.2)
  have localNear : |ref o.ask x h-d|≤δ*d := by
    rw [show d=ref o.ask Z h by rfl,OriginalMainProxyRadial.expansion o.ask h x,
      OriginalMainProxyRadial.expansion o.ask h Z,←sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p pj
    have z := weights o.ask h p pj
    rw [←mul_sub,abs_mul,abs_of_nonneg z]
    exact (mul_le_mul_of_nonneg_left (each p pj) z).trans_eq (by ring)
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num)
  have δ1 : δ≤1 := (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    ((rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)).trans (by norm_num))
  have d0 : 0≤d := refNonneg _ _ _
  have dll : ref o.ask x h≤2*d := by
    have b := (abs_le.mp localNear).2
    have q := mul_le_mul_of_nonneg_right δ1 d0
    linarith only [b,q]
  apply (abs_sub_le _ _ _).trans (add_le_add closeLocal localNear |>.trans ?_)
  calc
    _ ≤ δ*(2*d)+δ*d := add_le_add_left (mul_le_mul_of_nonneg_left dll δ0) _
    _ = 3*δ*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [δ,OriginalScalarScoreTypical.delta];linarith only [rpow_nonneg (zero_le_one.trans geo.1) (-(1/4:ℝ))]) d0

end PhysicalLateAuxiliaryScalarTypical
#print axioms PhysicalLateAuxiliaryScalarTypical.arithmetic
