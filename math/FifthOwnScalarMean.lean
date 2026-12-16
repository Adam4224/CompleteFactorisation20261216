module

public import FifthOwnProxyLaw

@[expose] public section

/-! Astra 6.2. A single fixed progression of the physical fifth source.
The determinant content is one, on every rational field, including those
on which the rational histogram is exceptional. -/
noncomputable section
namespace FifthOwnScalarMean
open Filter Real Finset FifthFittedRectangle FifthSignedRectangle FifthRetainedPair
open FifthWindowCase PhasePooling SignedCellTransport IntegerInputScales
open scoped BigOperators Classical

/-- The sole content has mass one. The estimate holds for either signed
evaluation residue and includes the full unsigned-integer cell endpoints. -/
theorem phase (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀(h a : ℕ) (w : Window 1) (f : Fit N C w h), h.Coprime a →
    |average (ProgressionSieve.progression w.start w.len h a) f.residual|≤
      2*f.d*exp (-(39*ShortDescent.rate N)) := by
  filter_upwards [oneAxis rh C Cp.le,FifthPhaseDiscrepancy.physical grh 2048 1 (by norm_num) zero_lt_one,
    IntegerInputScales.geometry] with N axis physical geo
  intro h a w f co
  have vp : 1≤parentV N := by unfold parentV;exact Nat.one_le_pow _ _ (by decide)
  have sq : 1≤(parentV N)^2 := Nat.one_le_pow _ _ vp
  have bound : 1≤2*(parentV N)^2 := Nat.mul_le_mul (by decide : 1≤2) sq
  obtain ⟨s,_,_,sd,sr,energyBound,_⟩ := axis 1 h 1 w f (by decide) (dvd_refl 1) (Nat.coprime_one_right h) bound
  have hp := f.hp
  have lp : 0<w.len := (Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide
  have supp : PhysicalPhases.supportedOn 1 h := fun p pp dvd => False.elim (pp.not_dvd_one dvd)
  have one := physical s.y s.x w.len h 1 1 1 a s.d hp (by decide) lp s.short (by decide)
    (Nat.coprime_one_right h) supp co s.logLower s.smallM s.largeLen s.mesh s.density
  let R := ShortDescent.rate N
  let A := s.profile 2048 1 1
  change (FifthSignedRectangle.energy 1 (s.profile 2048 1))≤f.d^2*exp (-(79*R)) at energyBound
  have en : A^2≤f.d^2*exp (-(79*R)) := by simpa [A,FifthSignedRectangle.energy] using energyBound
  have near : |average (ProgressionSieve.progression w.start w.len h a) f.residual-A|≤
      f.d*exp (-(80*R)) := by
    rw [s.start,←sr,←sd]
    simpa only [A,R,ShortDescent.rate,ShortScoreDenominator.R,PhaseSide.profile,PhaseSide.residual,
      Nat.mul_one,Nat.gcd_one_right] using! one
  have R0 : 0≤R := rpow_nonneg (zero_le_one.trans geo.1) _
  have d0 : 0≤f.d := sd ▸ (exp_pos _).le.trans s.density
  have ep : exp (-(79*R))≤exp (-(39*R))^2 := by
    rw [pow_two,←exp_add];exact exp_le_exp.mpr (by linarith only [R0])
  have root : |A|≤f.d*exp (-(39*R)) := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg d0 (exp_pos _).le)
    rw [mul_pow]
    exact en.trans (mul_le_mul_of_nonneg_left ep (sq_nonneg f.d))
  have eps := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -(80*R)≤ -(39*R) by linarith only [R0])) d0
  have tri := abs_sub_le (average (ProgressionSieve.progression w.start w.len h a) f.residual) A 0
  simp only [sub_zero] at tri
  linarith only [tri,near,root,eps]


/-- The phase bound on the very same interval and signed statistic used
by the coefficient draw, with all radial endpoints fixed by the schedule. -/
theorem bin (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀(h b a : ℕ) (t : ℝ), 0<h → (parentV N:ℝ)/2≤b → b≤parentV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N → h.Coprime a →
    let X := ShortScorePhysicalWidth.outer N 1 h b t
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    ∀i<bins N C, let r := mesh N C
    let x := PhysicalGeometricCells.node X r (i+1)
    let len := PhysicalGeometricCells.length X r i
    let P := ProgressionSieve.progression (x+1) len h a
    |average P (residual N h X C)|≤2*((D N)^(64*(C+2)+1)*d)*exp (-(39*ShortDescent.rate N)) := by
  filter_upwards [phase rh grh C Cp,FifthFittedRectangle.meshFit C Cp,FifthRetainedPair.allWidths C Cp,
    FifthRetainedPair.densityAtAnchor rh C Cp.le,FifthRetainedPair.meshPositive C Cp] with N bound fit widths atX r0
  intro h b a t hp strip box t0 t1 height co X d i hi r x len P
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have y1 : 1≤childY N := by unfold childY;exact Nat.one_le_pow _ _ (by decide)
  have V1 : 1≤parentV N := by unfold parentV;exact Nat.one_le_pow _ _ (by decide)
  have vs : 1≤(parentV N)^2 := Nat.one_le_pow _ _ V1
  have det : 1*1≤2*childY N*(parentV N)^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1≤2) y1) vs
  have wide := widths 1 h b 1 t (by decide) hp (by decide) strip box det t0 t1 height i hi
  let w : Window 1 := ⟨fun _ => 0,h*1,by simpa using hp, x+1,len,wide,1,by decide,0,1,by norm_num⟩
  obtain ⟨f,fx,fq,fb,ft⟩ := fit 1 h b 1 t (by decide) hp (by decide) strip box det t0 t1 height i hi w rfl rfl rfl
  let rc : RadialCell N h X C w := ⟨f,i,hi,fx,rfl,by rw [fq,fb,ft]⟩
  have comp := (atX h 1 X w rc).2.2
  have agree (m) (inP : m∈P) : residual N h X C m=f.residual m :=
    cellAgreement rc X0 r0 (Finset.mem_filter.mp inP).1
  have av : average P (residual N h X C)=average P f.residual := by
    unfold average
    rw [sum_congr rfl agree]
  rw [av]
  apply (bound h a w f co).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left comp (by norm_num)) (exp_pos _).le


section Lattice
open PhysicalSignedPartition PhysicalCellCover PhysicalGeometricCells
variable {h : ℕ} (G : Grid h) (F : ℤ) (hp : 0<h)

/-- Use the nonnegative step. Changing the sign of a lattice index reflects
the centered one-dimensional Gaussian. -/
def value (h : ℕ) (F j : ℤ) := F+(h:ℤ)*j

def window (i : Slot G) : Window 1 :=
  let I := chart G i
  ⟨fun _ => F,h,hp,I.start,I.len,I.wide,I.sign,I.unit,0,1,zero_lt_one⟩

def naturals (i : Slot G) := ((window G F hp i).side (by decide)).points 0
def lift (i : Slot G) := (window G F hp i).index 0
def indices (i : Slot G) := (naturals G F hp i).image (lift G F hp i)

theorem observed {i : Slot G} {m : ℕ} (inside : m∈naturals G F hp i) :
    value h F (lift G F hp i m)=(chart G i).sign*(m:ℤ) := by
  let w := window G F hp i
  have z := w.recovered (by decide) 0 m inside
  exact z

theorem magnitude {i : Slot G} {m : ℕ} (inside : m∈naturals G F hp i) :
    (value h F (lift G F hp i m)).natAbs=m := by
  rw [observed G F hp inside,Int.natAbs_mul,Int.natAbs_natCast]
  have u := (chart G i).unit
  have s : (chart G i).sign=1 ∨ (chart G i).sign= -1 := by
    rcases i with ⟨i,b⟩;cases b <;> simp [chart,PhysicalSignedPartition.sign]
  rcases s with e|e <;> simp [e]

theorem injectiveOn (i : Slot G) : Set.InjOn (lift G F hp i) (naturals G F hp i) := by
  intro m hm n hn same
  rw [←magnitude G F hp hm,←magnitude G F hp hn,same]

theorem indexIff (i : Slot G) (j : ℤ) :
    j∈indices G F hp i ↔ member (chart G i) (value h F j) := by
  let I := chart G i
  let w := window G F hp i
  constructor
  · intro H
    obtain ⟨m,hm,rfl⟩ := mem_image.mp H
    rw [observed G F hp hm]
    obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hm).1
    change (I.start:ℤ)≤I.sign*(I.sign*(m:ℤ)) ∧ I.sign*(I.sign*(m:ℤ)) < ((I.start+I.len:ℕ):ℤ)
    rw [←mul_assoc,I.unit,one_mul]
    exact ⟨Int.ofNat_le.mpr lo,Int.ofNat_lt.mpr hi⟩
  · intro H
    obtain ⟨m,inside,eq⟩ := w.inInterval (by decide) 0 j H.1 H.2
    exact mem_image.mpr ⟨m,inside,eq⟩

theorem disjointSlots : (Set.univ : Set (Slot G)).PairwiseDisjoint (indices G F hp) := by
  intro i _ k _ neq
  apply disjoint_left.mpr
  intro j j1 j2
  exact neq (PhysicalSignedPartition.unique G ((indexIff G F hp i j).mp j1) ((indexIff G F hp k j).mp j2))

theorem cover (j : ℤ) : (∃i : Slot G,j∈indices G F hp i) ↔
    ∃i<G.J,(value h F j).natAbs∈block G.X G.r i := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.1,i.1.isLt,((charIff G _ _).mp ((indexIff G F hp i j).mp hi)).1⟩
  · intro H
    obtain ⟨lo,hi⟩ := (covers G.xp G.rp G.J _).mp H
    obtain ⟨i,mem⟩ := radial G (value h F j) lo hi
    exact ⟨i,(indexIff G F hp i j).mpr mem⟩

/-- Cellwise comparison for positive observables. The least mass in the
cell is taken after fixing the actual field and the signed congruence. -/
theorem priceCell {α : Type*} [DecidableEq α] (S : Finset α) (w f u : α→ℝ)
    (K δ : ℝ) (K0 : 0≤K) (δ0 : 0≤δ) (w0 : ∀x∈S,0≤w x)
    (f0 : ∀x∈S,0≤f x) (u0 : ∀x∈S,0≤u x)
    (comparison : ∀x∈S,∀v∈S,w x≤K*w v)
    (averagePrice : (∑x∈S,u x)≤(∑x∈S,f x)+(S.card:ℝ)*δ) :
    (∑x∈S,w x*u x)≤K*(∑x∈S,w x*f x)+K*δ*(∑x∈S,w x) := by
  by_cases e : S.Nonempty
  · obtain ⟨v,hv,minimum⟩ := S.exists_min_image w e
    have lo := w0 v hv
    have coeff := mul_nonneg K0 lo
    have up := sum_le_sum (s:=S) (fun x hx => mul_le_mul_of_nonneg_right (comparison x hx v hv) (u0 x hx))
    rw [←mul_sum] at up
    have down := sum_le_sum (s:=S) (fun x hx => mul_le_mul_of_nonneg_right (minimum x hx) (f0 x hx))
    rw [←mul_sum] at down
    have flat := sum_le_sum (s:=S) minimum
    simp only [sum_const,nsmul_eq_mul] at flat
    have main := mul_le_mul_of_nonneg_left down K0
    have err := mul_le_mul_of_nonneg_left flat (mul_nonneg K0 δ0)
    have priced := up.trans (mul_le_mul_of_nonneg_left averagePrice coeff)
    linarith only [show K*w v*((∑ x ∈ S,f x)+(S.card:ℝ)*δ)=
      K*(w v*(∑ x ∈ S,f x))+K*δ*((S.card:ℝ)*w v) by ring,priced,main,err]
  · simp [not_nonempty_iff_eq_empty.mp e]

/-- Sum the positive price on the disjoint reflected intervals, allowing
zero proxy off the retained band. The ambient mass can be countably infinite. -/
theorem allCells (w f u : ℤ→ℝ) (K δ : ℝ) (K0 : 0≤K) (δ0 : 0≤δ)
    (w0 : ∀j,0≤w j) (f0 : ∀j,0≤f j) (ws : Summable w) (fs : Summable (fun j => w j*f j))
    (outside : ∀j,(¬∃i : Slot G,j∈indices G F hp i) → u j=0)
    (within : ∀i : Slot G,
      (∑j∈indices G F hp i,w j*u j)≤K*(∑j∈indices G F hp i,w j*f j)+K*δ*(∑j∈indices G F hp i,w j)) :
    (∑'j,w j*u j)≤K*(∑'j,w j*f j)+K*δ*(∑'j,w j) := by
  let S := univ.biUnion (indices G F hp)
  have dis := disjointSlots G F hp
  have split (g : ℤ→ℝ) : (∑j∈S,g j)=∑i : Slot G,∑j∈indices G F hp i,g j := by
    exact sum_biUnion (by simpa only [coe_univ] using dis)
  have same : (∑'j,w j*u j)=∑j∈S,w j*u j := tsum_eq_sum (fun j hj => by
    apply mul_eq_zero_of_right
    apply outside
    rintro ⟨i,hi⟩
    exact hj (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩))
  have sum := sum_le_sum (s:=univ) (fun i _ => within i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←split,←split,←split] at sum
  rw [same]
  exact sum.trans (add_le_add
    (mul_le_mul_of_nonneg_left (fs.sum_le_tsum S (fun j _ => mul_nonneg (w0 j) (f0 j))) K0)
    (mul_le_mul_of_nonneg_left (ws.sum_le_tsum S (fun j _ => w0 j)) (mul_nonneg K0 δ0)))

theorem sumLift (i : Slot G) (v : ℕ→ℝ) :
    (∑j∈indices G F hp i,v (value h F j).natAbs)=∑m∈naturals G F hp i,v m := by
  rw [indices,sum_image (fun m hm n hn eq => injectiveOn G F hp i hm hn eq)]
  exact sum_congr rfl (fun m hm => congrArg v (magnitude G F hp hm))

theorem cardIndices (i : Slot G) : (indices G F hp i).card=(naturals G F hp i).card :=
  card_image_iff.mpr (injectiveOn G F hp i)

theorem binPrice (i : Slot G) (f u : ℕ→ℝ) (w : ℤ→ℝ) (δ K : ℝ) (δ0 : 0≤δ) (K0 : 0≤K)
    (w0 : ∀j,0≤w j) (f0 : ∀m,0≤f m) (u0 : ∀m,0≤u m)
    (compare : ∀j∈indices G F hp i,∀k∈indices G F hp i,w j≤K*w k)
    (meanBound : |average (naturals G F hp i) (fun m => f m-u m)|≤δ) :
    (∑j∈indices G F hp i,w j*u (value h F j).natAbs)≤
      K*(∑j∈indices G F hp i,w j*f (value h F j).natAbs)+K*δ*(∑j∈indices G F hp i,w j) := by
  apply priceCell _ _ _ _ _ _ K0 δ0 (fun j _ => w0 j) (fun j _ => f0 _) (fun j _ => u0 _) compare
  rw [sumLift,sumLift,cardIndices]
  let P := naturals G F hp i
  have pos : (0:ℝ)<P.card := Nat.cast_pos.mpr (card_pos.mpr
    (((window G F hp i).side (by decide)).inhabited 0))
  have bound := (abs_le.mp meanBound).1
  change -δ≤(∑m∈P,(f m-u m))/(P.card:ℝ) at bound
  rw [sum_sub_distrib] at bound
  have est := (le_div_iff₀ pos).mp bound
  change (∑m∈P,u m)≤(∑m∈P,f m)+(P.card:ℝ)*δ
  linarith only [est]

theorem residueUnit (i : Slot G) (base : h.Coprime F.natAbs) :
    h.Coprime ((window G F hp i).residue 0) := by
  let w := window G F hp i
  letI : NeZero h := ⟨hp.ne'⟩
  letI : NeZero w.period := ⟨w.pp.ne'⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have changeRes : ((w.residue 0:ℕ):ZMod h)=(((chart G i).sign*F:ℤ):ZMod h) := ZMod.natCast_zmod_val _
  by_contra bad
  obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd bad
  have dh := dvd_trans div (Nat.gcd_dvd_left _ _)
  have dr := dvd_trans div (Nat.gcd_dvd_right _ _)
  let z : ℤ := (chart G i).sign*F
  have eqmod : (h:ℤ)∣((w.residue 0:ℕ):ℤ)-z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr changeRes
  have pi : (p:ℤ)∣z := by
    have e : (p:ℤ)∣((w.residue 0:ℕ):ℤ)-z := dvd_trans (by exact_mod_cast dh) eqmod
    have a : (p:ℤ)∣((w.residue 0:ℕ):ℤ) := by exact_mod_cast dr
    simpa only [sub_sub_cancel] using dvd_sub a e
  have id : z.natAbs=F.natAbs := by
    rcases i with ⟨i,bit⟩
    cases bit <;> simp [z,chart,PhysicalSignedPartition.sign]
  have divides : p∣F.natAbs := by rw [←id];exact Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr (dvd_refl p)).trans (by
    exact_mod_cast (Int.natAbs_dvd_natAbs.mpr pi)))
  exact pp.not_dvd_one (base ▸ Nat.dvd_gcd dh divides)

private theorem oscillationCost : ∀ᶠ N : ℕ in atTop,
    Real.pi*(2*(16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))))*(2*(32*(N.size:ℝ)^11))≤log 2 := by
  filter_upwards [ShortDescent.bitPrice,geometry] with N price geo
  let R := ShortDescent.rate N
  have dp := zero_le_one.trans geo.1
  have d3 : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
  have de : 1≤(mainDegree N:ℝ) := by exact_mod_cast (show 1≤mainDegree N from (by decide : 1≤3).trans d3)
  have ll : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [de])
  have zz : 0≤2*(D N)^(1/6:ℝ)*(lam N)^2 := mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg dp _)) (sq_nonneg _)
  have r1 : 1≤R := one_le_rpow geo.1 (by norm_num)
  have meshLarge : R≤ShortDescent.meshCost N := by change R≤1000*R+_+_; linarith only [ll,zz,r1]
  have paid := mul_le_mul_of_nonneg_right price (exp_pos (-(ShortDescent.meshCost N))).le
  rw [←exp_add] at paid
  have small : exp (R+ -(ShortDescent.meshCost N))≤1 := exp_le_one_iff.mpr (by linarith only [meshLarge])
  have jj := mul_nonneg (pow_nonneg (Nat.cast_nonneg N.size : (0:ℝ)≤N.size) 22)
    (exp_pos (-(ShortDescent.meshCost N))).le
  have smallPi := mul_le_mul_of_nonneg_right Real.pi_le_four jj
  have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  nlinarith only [paid,small,jj,smallPi,l2]

private theorem gaussianCompare {u v A δ : ℝ} (hu : |u|≤A) (hv : |v|≤A) (diff : |v-u|≤2*δ)
    (cash : Real.pi*(2*δ)*(2*A)≤log 2) :
    exp (-Real.pi*u^2)≤2*exp (-Real.pi*v^2) := by
  have sq := (GaussianCells.squareDiff v u).trans (mul_le_mul diff (add_le_add hv hu)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans diff))
  have h := mul_le_mul_of_nonneg_left ((le_abs_self (v^2-u^2)).trans sq) Real.pi_pos.le
  rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
  exact exp_le_exp.mpr (by nlinarith only [h,cash])


theorem gaussianOnBin (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀(h b : ℕ) (F : ℤ) (t S : ℝ) (hp : 0<h),
      (parentV N:ℝ)/2≤b → b≤parentV N → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
      0<S → let X := ShortScorePhysicalWidth.outer N 1 h b t
      X=8*(N.size:ℝ)^11*((h:ℝ)*S) → |(F:ℝ)|≤X →
      ∀G : Grid h,G.X=X → G.r=mesh N C → G.J=bins N C →
      ∀i : Slot G,∀j∈indices G F hp i,∀k∈indices G F hp i,
        GaussianFibres.gaussian S j≤2*GaussianFibres.gaussian S k := by
  filter_upwards [oscillationCost,FifthFittedRectangle.axisGeometry rh C Cp.le,FifthFittedRectangle.meshFit C Cp] with N paid geom fits
  intro h b F t S hp strip box t0 t1 height Sp X extent center G gX gr gj i j hj k hk
  let w0 := window G F hp i
  let T := (h:ℝ)*S
  have Tp : 0<T := mul_pos (Nat.cast_pos.mpr hp) Sp
  let w : Window 1 := {w0 with center := F, width := T, wp := Tp}
  have y1 : 1≤childY N := by unfold childY;exact Nat.one_le_pow _ _ (by decide)
  have V1 : 1≤parentV N := by unfold parentV;exact Nat.one_le_pow _ _ (by decide)
  have vs : 1≤(parentV N)^2 := Nat.one_le_pow _ _ V1
  have det : 1*1≤2*childY N*(parentV N)^2 := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1≤2) y1) vs
  have ii : i.1.val<bins N C := gj ▸ i.1.isLt
  have st : w.start=node X (mesh N C) (i.1.val+1)+1 := by
    change node G.X G.r (i.1.val+1)+1=_;rw [gX,gr]
  have len : w.len=length X (mesh N C) i.1.val := by change length G.X G.r _=_;rw [gX,gr]
  obtain ⟨f,_,fq,fb,ft⟩ := fits 1 h b 1 t (by decide) hp (by decide) strip box det t0 t1 height
    i.1.val ii w st len (Nat.mul_one h).symm
  have width : ShortScorePhysicalWidth.outer N f.q h f.b f.t=8*(N.size:ℝ)^11*w.width := by rw [fq,fb,ft];exact extent
  have cent : |w.center|≤ShortScorePhysicalWidth.outer N f.q h f.b f.t := by rw [fq,fb,ft];exact center
  obtain ⟨_,_,spread,start⟩ := geom 1 h w f width cent
  let δ := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
  let A := 32*(N.size:ℝ)^11
  let mid := PhysicalArithmeticRectangle.coordStart f.kp w
  have data (z : ℤ) (mem : z∈indices G F hp i) : |(z:ℝ)/S-mid|≤δ ∧ |(z:ℝ)/S|≤A := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp mem
    have obs := congrArg (fun z : ℤ => (z:ℝ)) (observed G F hp hm)
    simp only [value,Int.cast_add,Int.cast_mul,Int.cast_natCast] at obs
    have coord : (w.side f.kp).coordinate m=(lift G F hp i m:ℝ)/S := by
      change (((chart G i).sign:ℝ)*m-F)/((h:ℝ)*S)=_
      apply (div_eq_div_iff (mul_pos (Nat.cast_pos.mpr hp) Sp).ne' Sp.ne').mpr
      linarith only [show (((chart G i).sign:ℝ)*m-F)*S=((h:ℝ)*lift G F hp i m)*S by rw [←obs];ring]
    have q := (PhysicalArithmeticRectangle.variation f.kp w 0 m hm).trans spread
    rw [coord] at q
    change |(lift G F hp i m:ℝ)/S-mid|≤δ at q
    have tri := abs_sub_le ((lift G F hp i m:ℝ)/S) mid 0
    simp only [sub_zero] at tri
    refine ⟨q,?_⟩
    change |mid|+δ≤A at start
    linarith only [q,tri,start]
  obtain ⟨a,au⟩ := data j hj
  obtain ⟨b,bu⟩ := data k hk
  have sub := abs_sub_le ((k:ℝ)/S) mid ((j:ℝ)/S)
  rw [abs_sub_comm mid] at sub
  have distance : |(k:ℝ)/S-(j:ℝ)/S|≤2*δ := by linarith only [sub,a,b]
  exact gaussianCompare au bu distance paid
end Lattice


def pointWidth (n a b : ℕ) (σ : ℝ) := σ*((b:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) ((a:ℝ)/b)‖)

def pointWeight (n a b : ℕ) (σ : ℝ) (k : ℤ) (kn : k≠0) (j : ℤ) :=
  CoefficientLaw.mass (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n a b)
    (PhysicalScalarException.flip k kn j)

private theorem frameNonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {σ : ℝ} (sp : 0≤σ) (b : Fin n→E) : 0≤KernelSmoothing.scaleProduct σ b := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (div_nonneg sp (norm_nonneg _)) (ih _)

theorem pointWeightCompare {N n a b : ℕ} {σ : ℝ} (k : ℤ) (kn : k≠0)
    (large : 2000≤(N.size:ℝ)) (small : n+2≤N.size) (prim : a.Coprime b)
    (ab : a≤b) (bp : 0<b) (sp : 0<σ) (wide : (b:ℝ)≤σ/(2*N.size)) (j l : ℤ)
    (gauss : GaussianFibres.gaussian (pointWidth n a b σ) j≤2*GaussianFibres.gaussian (pointWidth n a b σ) l) :
    pointWeight n a b σ k kn j≤4*pointWeight n a b σ k kn l := by
  let e := GaussianFibres.thetaError (σ/sqrt ((a:ℝ)^2+(b:ℝ)^2))
  let A := KernelSmoothing.scaleProduct σ (LinearCoefficientFibre.columns (n+1) (LinearCoefficientFibre.realLine (a:ℤ) b))
  have A0 : 0≤A := frameNonneg sp.le _
  let g := GaussianFibres.gaussian (pointWidth n a b σ)
  let flip := PhysicalScalarException.flip k kn
  have sym (i : ℤ) : g (flip i)=g i := by
    change exp (-Real.pi*((((CoefficientRectangles.orientation k*i:ℤ):ℝ))/pointWidth n a b σ)^2)=_
    unfold CoefficientRectangles.orientation
    split <;> simp [g,GaussianFibres.gaussian,neg_div]
  obtain ⟨u,v,bez⟩ := prim.isCoprime
  obtain ⟨fine,price⟩ := FifthOwnProxyLaw.kernelFactor large small (Nat.cast_nonneg a)
    (Nat.cast_le.mpr ab) (Nat.cast_pos.mpr bp) wide
  have bounded := ScalarCoefficientPlane.actualBounds n (a:ℤ) b u v (Int.natCast_pos.mpr bp) bez sp
  simp only [Int.cast_natCast] at bounded
  have eq (i : ℤ) : ScalarCoefficientPlane.lineWeight n a b σ (flip i)=A*g i := by
    change _=A*g i
    rw [←sym]
    simp only [ScalarCoefficientPlane.lineWeight,A,g,pointWidth,Int.cast_natCast]
  have hi := (bounded fine (flip j)).2
  have lo := (bounded fine (flip l)).1
  rw [eq] at hi lo
  have base : 0<(1-e)^(n+1) := pow_pos (sub_pos.mpr fine) _
  have pf := (div_le_iff₀ base).mp price
  change g j≤2*g l at gauss
  calc
    _ ≤ (1+e)^(n+1)*(A*g j) := hi
    _ ≤ (2*(1-e)^(n+1))*(A*(2*g l)) := mul_le_mul pf
      (mul_le_mul_of_nonneg_left gauss A0) (mul_nonneg A0 (exp_pos _).le)
      (mul_nonneg (by norm_num) base.le)
    _ = 4*((1-e)^(n+1)*(A*g l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (by norm_num)

theorem proxyUnit (N h : ℕ) (X C : ℝ) (m : ℕ) : 0≤FifthOwnProxy.proxy N h X C m ∧ FifthOwnProxy.proxy N h X C m≤1 := by
  unfold FifthOwnProxy.proxy FifthRetainedPair.residual
  split
  · rename_i hit
    let i := Classical.choose hit
    let x := PhysicalGeometricCells.node X (mesh N C) (i+1)
    let len := PhysicalGeometricCells.length X (mesh N C) i
    let d := FifthRadialDensity.ρ N x
    have dn : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    let o := PhysicalSignedPhase.Test.ordinary (y:=childY N)
    let z := ShortScoreDenominator.z N
    let s := m.gcd (DeterminantExceptions.modulus z h)
    let U := ShortScoreDenominator.U N 2048
    let v := PhysicalSignedPhase.proxy o x len h z U d s
    change 0≤ordinary N m-(ordinary N m-v) ∧ ordinary N m-(ordinary N m-v)≤1
    simp only [sub_sub_cancel]
    refine ⟨PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ dn _,?_⟩
    apply (min_le_left _ _).trans
    split
    · exact PhysicalPhaseBudget.cap _ o.read zero_le_one (fun j => (o.unit j).2)
    · exact zero_le_one
  · simp


/-- Reindexing the true pushforward by the sign of the physical step. -/
theorem pushSum (n a b : ℕ) (σ : ℝ) (ss : 1≤σ) (k F : ℤ) (kn : k≠0)
    (f : ℕ→ℝ) (unit : ∀m,|f m|≤1) :
    (∑'j,pointWeight n a b σ k kn j*f (value k.natAbs F j).natAbs)=
      ∑'c : Fin (n+2)→ℤ,CoefficientLaw.raw σ c*
        f (F+k*ScalarCoefficientPlane.target n a b c).natAbs := by
  let t := ScalarCoefficientPlane.target n a b
  let A := CoefficientLaw.raw (k:=n+2) σ
  let E := PhysicalScalarException.flip k kn
  let test (j : ℤ) := f (F+k*j).natAbs
  have reindexed := E.tsum_eq (fun j => CoefficientLaw.mass A t j*test j)
  have val (j : ℤ) : F+k*E j=value k.natAbs F j := by
    change F+k*(CoefficientRectangles.orientation k*j)=_
    rw [←mul_assoc,(CoefficientRectangles.orient k kn).2]
    rfl
  have toVec := CoefficientLaw.regroup t A (CoefficientLaw.summable ss) (fun _ => (exp_pos _).le) test (fun j => unit _)
  calc
    _ = ∑'j,CoefficientLaw.mass A t (E j)*test (E j) := tsum_congr (fun j => by simp only [test,val];rfl)
    _ = _ := reindexed.trans toVec.tsum_eq

theorem meanLift (n a b : ℕ) (σ : ℝ) (ss : 1≤σ) (k F : ℤ) (kn : k≠0) (f u : ℕ→ℝ)
    (fu : ∀m,|f m|≤1) (uu : ∀m,|u m|≤1) (δ : ℝ)
    (estimate : (∑'j,pointWeight n a b σ k kn j*u (value k.natAbs F j).natAbs)≤
      4*(∑'j,pointWeight n a b σ k kn j*f (value k.natAbs F j).natAbs)+
      4*δ*(∑'j,pointWeight n a b σ k kn j)) :
    let val := fun c => (F+k*ScalarCoefficientPlane.target n a b c).natAbs
    FibreWeights.mean (CoefficientLaw.raw σ) (fun c => u (val c))≤
      4*FibreWeights.mean (CoefficientLaw.raw σ) (fun c => f (val c))+4*δ := by
  intro val
  let A := CoefficientLaw.raw (k:=n+2) σ
  let mass := ∑'c,A c
  have mpos : 0<mass := FibreWeights.positive (CoefficientLaw.summable ss) (fun _ => (exp_pos _).le)
    (j:=fun _ => 0) (exp_pos _)
  have normal := pushSum n a b σ ss k F kn (fun _ => 1) (by norm_num)
  simp only [mul_one] at normal
  rw [pushSum n a b σ ss k F kn u uu,pushSum n a b σ ss k F kn f fu,normal] at estimate
  change (∑'c,A c*u (val c))/mass≤4*((∑'c,A c*f (val c))/mass)+4*δ
  apply (div_le_iff₀ mpos).mpr
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ mpos.ne']
  exact estimate

theorem idealScalar (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀(n a b : ℕ) (F k : ℤ), n+2=mainDegree N → n+2≤N.size →
    a.Coprime b → a≤b → 0<b → (parentV N:ℝ)/2≤b → b≤parentV N →
    k≠0 → k.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N → k.natAbs.Coprime F.natAbs →
    let X := ShortScorePhysicalWidth.outer N 1 k.natAbs b ((a:ℝ)/b)
    |(F:ℝ)|≤X →
    let σ := ShortScorePhysicalWidth.sigma N
    let val := fun c => (F+k*ScalarCoefficientPlane.target n a b c).natAbs
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    let δ := 2*((D N)^(64*(C+2)+1)*d)*exp (-(39*ShortDescent.rate N))
    FibreWeights.mean (CoefficientLaw.raw σ) (fun c => FifthOwnProxy.proxy N k.natAbs X C (val c))≤
      4*FibreWeights.mean (CoefficientLaw.raw σ) (fun c => ordinary N (val c))+4*δ := by
  filter_upwards [bin rh grh C Cp,gaussianOnBin rh C Cp,FifthRetainedPair.allWidths C Cp,
    FifthRetainedPair.meshPositive C Cp, IntegerInputScales.geometry,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000] with N bound gauss widths rp geo nlarge
  intro n a b F k deg dsmall prim ab bp strip box kn height cop X center σ val d δ
  let h := k.natAbs
  have hp := Int.natAbs_pos.mpr kn
  let t := (a:ℝ)/b
  let S := pointWidth n a b σ
  have br := (Nat.cast_pos.mpr bp : (0:ℝ)<b)
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) br.le
  have t1 : t≤1 := (div_le_one br).mpr (Nat.cast_le.mpr ab)
  have big : 2000≤(N.size:ℝ) := by exact_mod_cast nlarge
  have jp : 0<N.size := by exact_mod_cast (show (0:ℝ)<N.size by linarith only [big])
  have sp : 0<σ := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide : 0<2))) (Nat.pow_pos jp)
  have ss : (1:ℝ)≤σ := by exact_mod_cast sp
  have Spos : 0<S := mul_pos (Nat.cast_pos.mpr sp) (mul_pos (pow_pos br _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have ext : X=8*(N.size:ℝ)^11*((h:ℝ)*S) := by
    dsimp only [X,ShortScorePhysicalWidth.outer,S,pointWidth]
    rw [←deg]
    simp only [Nat.cast_one,div_one,show n+2-1=n+1 by omega,h]
    ring
  have X0 : 0≤X := by rw [ext];positivity
  have y1 : 1≤childY N := by unfold childY;exact Nat.one_le_pow _ _ (by decide)
  have V1 : 1≤parentV N := by unfold parentV;exact Nat.one_le_pow _ _ (by decide)
  have det : 1*1≤2*childY N*(parentV N)^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1≤2) y1) (Nat.one_le_pow _ _ V1)
  let G : PhysicalSignedPartition.Grid h := ⟨X,mesh N C,bins N C,X0,rp,fun i => by
    simpa only [Nat.mul_one] using widths 1 h b 1 t (by decide) hp (by decide) strip box det t0 t1 height i i.isLt⟩
  let u := FifthOwnProxy.proxy N h X C
  let f := ordinary N
  let w := pointWeight n a b σ k kn
  have Uunit (m) := proxyUnit N h X C m
  have test (m) : 0≤f m ∧ f m≤1 := PhysicalSignedPhase.Test.unit (.ordinary (y:=childY N)) m
  have w0 (j) : 0≤w j := tsum_nonneg (fun _ => (exp_pos _).le)
  have ws : Summable w := (PhysicalScalarException.flip k kn).summable_iff.mpr
    (CoefficientLaw.massSummable _ _ (CoefficientLaw.summable ss) (fun _ => (exp_pos _).le))
  have fs := CoefficientLaw.boundedMul ws w0 (fun j => f (value h F j).natAbs)
    (fun j => (abs_of_nonneg (test _).1).le.trans (test _).2)
  have dp : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have δ0 : 0≤δ := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) dp)) (exp_pos _).le
  apply meanLift n a b σ ss k F kn f u (fun j => (abs_of_nonneg (test _).1).le.trans (test _).2)
    (fun j => (abs_of_nonneg (Uunit _).1).le.trans (Uunit _).2) δ
  apply allCells G F hp w (fun j => f (value h F j).natAbs) (fun j => u (value h F j).natAbs)
    4 δ (by norm_num) δ0 w0 (fun _ => (test _).1) ws fs
  · intro j outside
    have miss := mt (cover G F hp j).mpr outside
    change ¬∃i<bins N C,(value h F j).natAbs∈PhysicalGeometricCells.block X (mesh N C) i at miss
    simp only [u,FifthOwnProxy.proxy,FifthRetainedPair.residual,dif_neg miss,sub_self]
  · intro i
    apply binPrice G F hp i f u w δ 4 δ0 (by norm_num) w0 (fun _ => (test _).1) (fun _ => (Uunit _).1)
    · intro j inJ l inL
      apply pointWeightCompare k kn big dsmall prim ab bp (Nat.cast_pos.mpr sp) (FifthOwnProxyLaw.sigmaBound box big) j l
      exact gauss h b F t S hp strip box t0 t1 height Spos ext center G rfl rfl rfl i j inJ l inL
    · let a' := (window G F hp i).residue 0
      have H := bound h b a' t hp strip box t0 t1 height (residueUnit G F hp i cop) i.1 i.1.isLt
      change |average (naturals G F hp i) (FifthRetainedPair.residual N h X C)|≤δ at H
      simpa only [u,f,FifthOwnProxy.proxy,sub_sub_cancel] using H

end FifthOwnScalarMean
#print axioms FifthOwnScalarMean.cover
#print axioms FifthOwnScalarMean.bin
#print axioms FifthOwnScalarMean.phase
#print axioms FifthOwnScalarMean.idealScalar
