module

public import FifthPhaseDiscrepancy
public import PhysicalArithmeticRectangle

@[expose] public section

/-! Astra 6.2. The two fifth-source residuals on one actual reflected
rectangle, first over the original determinant tags and then over points. -/

noncomputable section
namespace FifthSignedRectangle
open Filter Real Finset FiniteExpectation IntegerInputScales ShortScoreDenominator
open PhasePooling SignedCellTransport CoefficientCellLaw PhysicalCommonContent
open CoefficientPhaseLattice CoefficientRectangles BinaryCoefficientLaw PhysicalCoefficientGrid
open scoped Topology BigOperators Classical

def energy (K : ℕ) (A : ℕ → ℝ) : ℝ :=
  (∑ t∈K.divisors,((K/t).totient:ℝ)*(A t)^2)/(K:ℝ)

/-- Cauchy--Schwarz with the exact common-content law. The uniform phase
errors add to the square-root energies without any pointwise content cap. -/
theorem uniformResidual (a h K k : ℕ) (Kp : 0<K) (kp : 0<k) (divides : K∣k) (cop : h.Coprime K)
    (F G A B : ℕ → ℝ) (u v E₁ E₂ : ℝ) (u0 : 0≤u) (v0 : 0≤v)
    (left : ∀ j∈range k, |F j-A (SignedPhases.key a h K j)|≤u)
    (right : ∀ j∈range k, |G j-B (SignedPhases.key a h K j)|≤v)
    (leftEnergy : energy K A≤E₁) (rightEnergy : energy K B≤E₂) :
    (∑ j∈range k,|F j*G j|)/(k:ℝ) ≤ (sqrt E₁+u)*(sqrt E₂+v) := by
  let law := SignedPhases.uniform k kp
  let t := SignedPhases.key a h K
  let a' := fun j => |A (t j)|
  let b' := fun j => |B (t j)|
  have shape (C : ℕ→ℝ) : law.mean (fun j => (C (t j))^2)=energy K C :=
    (SignedPhases.uniformMean _ _ _).trans (SignedPhases.phaseMean a h K k Kp kp divides cop (fun z => (C z)^2))
  have absMean (C : ℕ→ℝ) (E : ℝ) (bound : energy K C≤E) :
      law.mean (fun j => |C (t j)|)≤sqrt E := by
    have mix := law.cs (fun j => |C (t j)|) (fun _ => 1)
    simp only [mul_one,sq_abs,one_pow,law.mean_const,sqrt_one,shape C] at mix
    exact mix.trans (sqrt_le_sqrt bound)
  have cross : law.mean (fun j => a' j*b' j)≤sqrt E₁*sqrt E₂ := by
    have cs := law.cs a' b'
    simp only [a',b',sq_abs,shape A,shape B] at cs
    exact cs.trans (mul_le_mul (sqrt_le_sqrt leftEnergy) (sqrt_le_sqrt rightEnergy)
      (sqrt_nonneg _) (sqrt_nonneg _))
  have point (j : ℕ) (hj : j∈law.support) : |F j*G j|≤(a' j+u)*(b' j+v) := by
    have aBound : |F j|≤a' j+u := by
      have tri := abs_sub_le (F j) (A (t j)) 0
      simp only [sub_zero] at tri
      exact tri.trans (by dsimp only [a'];linarith only [left j hj])
    have bBound : |G j|≤b' j+v := by
      have tri := abs_sub_le (G j) (B (t j)) 0
      simp only [sub_zero] at tri
      exact tri.trans (by dsimp only [b'];linarith only [right j hj])
    rw [abs_mul]
    exact mul_le_mul aBound bBound (abs_nonneg _) (add_nonneg (abs_nonneg _) u0)
  rw [←SignedPhases.uniformMean k kp]
  change law.mean _≤_
  calc
    _ ≤ law.mean (fun j => (a' j+u)*(b' j+v)) := law.mono point
    _ = law.mean (fun j => a' j*b' j) + v*law.mean a' + u*law.mean b' + u*v := by
      have expansion : (fun j => (a' j+u)*(b' j+v)) =
          fun j => a' j*b' j+v*a' j+u*b' j+u*v := by funext j;ring
      rw [expansion]
      simp only [law.mean_add,law.mean_scale,law.mean_const]
    _ ≤ sqrt E₁*sqrt E₂+v*sqrt E₁+u*sqrt E₂+u*v :=
      add_le_add_left (add_le_add (add_le_add cross (mul_le_mul_of_nonneg_left (absMean A E₁ leftEnergy) v0))
        (mul_le_mul_of_nonneg_left (absMean B E₂ rightEnergy) u0)) _
    _ = _ := by ring

section NativeGrid

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)

/-- The same affine key applies to both true windows, even if either
coordinate is reflected. The tags still range over the full divided determinant. -/
theorem nativeKeys (form : FieldForm g n r a) (K : ℕ) (Kp : 0<K) (divides : K∣r.k.natAbs)
    (cop : a.h.natAbs.Coprime K) (I : leftInterval g n r a) (J : rightInterval g n r a) :
    let kp := Int.natAbs_pos.mpr (kNonzero g n r)
    let A := (a.x:ZMod K).val
    let B := ((-a.h:ℤ):ZMod K).val
    B.Coprime K ∧
    ∀ j∈range r.k.natAbs,
      ((leftWindow g n r a I).residue (Window.tag kp j)).gcd K=SignedPhases.key A B K j ∧
      ((rightWindow g n r a J).residue (Window.tag kp j)).gcd K=SignedPhases.key A B K j := by
  intro kp A B
  have common (j) := PhysicalCommonContent.phases g n r a form K divides Kp cop I J (Window.tag kp j)
  refine ⟨(common 0).1,?_⟩
  intro j hj
  have jEq : (Window.tag kp j).val=j := Nat.mod_eq_of_lt (mem_range.mp hj)
  have eq := (common j).2
  simpa only [jEq] using eq

/-- The original tag average has exactly the content law `φ(K/t)/K`
for each physical coordinate. -/
theorem nativeContent (form : FieldForm g n r a) (K : ℕ) (Kp : 0<K) (divides : K∣r.k.natAbs)
    (cop : a.h.natAbs.Coprime K) (I : leftInterval g n r a) (J : rightInterval g n r a) (test : ℕ→ℝ) :
    let k := r.k.natAbs
    let kp := Int.natAbs_pos.mpr (kNonzero g n r)
    let q := (∑ t∈K.divisors,((K/t).totient:ℝ)*test t)/(K:ℝ)
    ((∑ j∈range k,test (((leftWindow g n r a I).residue (Window.tag kp j)).gcd K))/(k:ℝ)=q) ∧
    ((∑ j∈range k,test (((rightWindow g n r a J).residue (Window.tag kp j)).gcd K))/(k:ℝ)=q) := by
  intro k kp q
  let A := (a.x:ZMod K).val
  let B := ((-a.h:ℤ):ZMod K).val
  obtain ⟨copB,keys⟩ := nativeKeys g n r a form K Kp divides cop I J
  have eq : (∑ j∈range k,test (SignedPhases.key A B K j))/(k:ℝ)=q :=
    SignedPhases.phaseMean A B K k Kp kp divides copB test
  constructor
  · rw [←eq]
    exact congrArg (fun s : ℝ => s/(k:ℝ)) (sum_congr rfl fun j hj => congrArg test (keys j hj).1)
  · rw [←eq]
    exact congrArg (fun s : ℝ => s/(k:ℝ)) (sum_congr rfl fun j hj => congrArg test (keys j hj).2)

end NativeGrid

/-- Conversion from the tag mean to the true Cartesian point measure.
Every tag contributes the product of its two actual phase cardinalities. -/
theorem weightedPoints {k : ℕ} (kp : 0<k) (l r : Window k) (f g : ℕ→ℝ) (B : ℝ) :
    let X := (l.side kp).points
    let Y := (r.side kp).points
    let u (j : ℕ) := |average (X j) f*average (Y j) g|
    let w (j : ℕ) := ((X j).card:ℝ)*(Y j).card
    let P := SignedCellTransport.points kp l r
    (∑ j∈range k,u j)/(k:ℝ)≤B →
    (∑ j∈range k,w j*u j)/(∑ j∈range k,w j)≤9*B ∧
    |(∑ p∈P,PhysicalSignedCell.F l r f g p)/(P.card:ℝ)|≤9*B := by
  intro X Y u w P tags
  let s₁ := (l.len:ℝ)/l.period
  let s₂ := (r.len:ℝ)/r.period
  let lo := s₁*s₂/4
  let mass := ∑ j∈range k,w j
  have lhsPos : 0<l.len := (Nat.mul_pos (by decide : 0<2) l.pp).trans_le l.wide
  have rhsPos : 0<r.len := (Nat.mul_pos (by decide : 0<2) r.pp).trans_le r.wide
  have s₁p : 0<s₁ := div_pos (Nat.cast_pos.mpr lhsPos) (Nat.cast_pos.mpr l.pp)
  have s₂p : 0<s₂ := div_pos (Nat.cast_pos.mpr rhsPos) (Nat.cast_pos.mpr r.pp)
  have lop : 0<lo := div_pos (mul_pos s₁p s₂p) (by norm_num)
  have box (j : ℕ) : lo≤w j ∧ w j≤9*lo := by
    have lbound := SignedPhases.cardinality l.start l.len l.period (l.residue (Window.tag kp j)) l.pp l.wide
    have rbound := SignedPhases.cardinality r.start r.len r.period (r.residue (Window.tag kp j)) r.pp r.wide
    have lower := mul_le_mul lbound.1 rbound.1 (show 0≤s₂/2 by positivity) (Nat.cast_nonneg _)
    have upper := mul_le_mul lbound.2 rbound.2 (Nat.cast_nonneg _) (show 0≤3*s₁/2 by positivity)
    change s₁/2*(s₂/2)≤w j at lower
    change w j≤3*s₁/2*(3*s₂/2) at upper
    dsimp only [lo]
    constructor <;> linarith only [lower,upper]
  have kPos : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have massBound : (k:ℝ)*lo≤mass := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s := range k) (fun j _ => (box j).1)
  have massPos := (mul_pos kPos lop).trans_le massBound
  have u0 (j) : 0≤u j := abs_nonneg _
  have B0 := (div_nonneg (sum_nonneg fun j _ => u0 j) kPos.le).trans tags
  have weighted : (∑ j∈range k,w j*u j)/mass≤9*B := by
    apply (div_le_iff₀ massPos).mpr
    have count := (div_le_iff₀ kPos).mp tags
    calc
      _ ≤ ∑ j∈range k,(9*lo)*u j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (box j).2 (u0 j)
      _ = (9*lo)*(∑ j∈range k,u j) := (mul_sum _ _ _).symm
      _ ≤ (9*lo)*(B*(k:ℝ)) := mul_le_mul_of_nonneg_left count (by positivity)
      _ = (9*B)*((k:ℝ)*lo) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left massBound (by positivity)
  refine ⟨weighted,?_⟩
  have pointCount : (P.card:ℝ)=mass := by
    change ((SignedCellTransport.points kp l r).card:ℝ)=mass
    rw [SignedCellTransport.points,card_image_of_injOn (placeInjective kp l r)]
    exact GaussianCells.cardCell _ _ _
  have pointSum : (∑ p∈P,PhysicalSignedCell.F l r f g p)=∑ j∈range k,SignedPhases.rectangular (X j) (Y j) f g := by
    change (∑ p∈SignedCellTransport.points kp l r,PhysicalSignedCell.F l r f g p)=_
    rw [SignedCellTransport.points,sum_image (placeInjective kp l r)]
    exact (sum_congr rfl (PhysicalSignedCell.observations kp l r f g)).trans (GaussianCells.actualSum _ _ _ _ _)
  rw [pointCount,pointSum,abs_div,abs_of_pos massPos]
  apply (div_le_div_of_nonneg_right _ massPos.le).trans weighted
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [SignedPhases.rectangularAverage,abs_mul,abs_of_nonneg (show 0≤w j by positivity)]

/-- Inputs for one scalar cell, with its actual integer origin, length,
modulus and reference density. -/
structure PhaseSide (N : ℕ) (c : ℝ) {k : ℕ} (w : Window k) (h : ℕ) where
  x : ℕ
  y : ℕ
  d : ℝ
  start : w.start=x+1
  period : w.period=h*k
  short : w.len≤x
  logLower : log (N:ℝ)/64≤log (x:ℝ)
  smallM : ((h*k:ℕ):ℝ)≤(x:ℝ)^(1/8:ℝ)
  largeLen : (x:ℝ)^(15/16:ℝ)≤w.len
  mesh : c*W N≤log ((w.len:ℝ)/(h*k:ℕ))
  density : exp (-(2048*H N))≤d

namespace PhaseSide

variable {N h k : ℕ} {c : ℝ} {w : Window k}

def residual (b : PhaseSide N c w h) (ρ : ℝ) (n : ℕ) : ℝ :=
  ScalarPopulations.ordinary b.y n-FifthPhaseDiscrepancy.clippedOrdinary N ρ b.y b.x w.len h b.d n

def profile (b : PhaseSide N c w h) (ρ : ℝ) (K t : ℕ) : ℝ :=
  ContentProjection.mean (ContentProjection.cell b.x w.len h) (fun n => n.gcd K) (b.residual ρ) t

def error (b : PhaseSide N c w h) : ℝ := b.d*exp (-(80*R N))

end PhaseSide

private theorem windowUnit {k : ℕ} (kp : 0<k) (F h q a : ℤ) (phase : Fin k→ℤ) (v : ℝ)
    (hp : 0<h) (qp : 0<q) (vp : 0<v) (I : Interval (h.natAbs*k)) (base : h.natAbs.Coprime a.natAbs)
    (j : Fin k) : h.natAbs.Coprime ((window kp F h q a phase v hp qp vp I).residue j) := by
  let W := window kp F h q a phase v hp qp vp I
  have p : 0<h.natAbs := Int.natAbs_pos.mpr hp.ne'
  have zero : (h:ZMod h.natAbs)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [Int.natCast_natAbs,abs_of_pos hp]
  have congruence : ((W.origin j):ZMod h.natAbs)=(a:ZMod h.natAbs) := by
    change ((a-h*phase j:ℤ):ZMod h.natAbs)=_
    push_cast
    rw [zero,zero_mul,sub_zero]
  have g : (W.origin j).natAbs.gcd h.natAbs=a.natAbs.gcd h.natAbs := by
    rw [←PhysicalCommonContent.residueGcd h.natAbs h.natAbs p dvd_rfl (W.origin j),congruence,
      PhysicalCommonContent.residueGcd h.natAbs h.natAbs p dvd_rfl a]
  have eq := PhysicalCommonContent.signGcd W h.natAbs (dvd_mul_right h.natAbs k) j
  exact (show (W.residue j).Coprime h.natAbs from eq.trans (g.trans base.symm)).symm

/-- The two fixed base gcd tests certify every reflected arithmetic phase. -/
theorem nativeUnits (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (I : leftInterval g n r a) (J : rightInterval g n r a)
    (unit₁ : a.h.natAbs.Coprime a.x.natAbs) (unit₂ : a.h'.natAbs.Coprime a.y.natAbs) :
    (∀ j,a.h.natAbs.Coprime ((leftWindow g n r a I).residue j)) ∧
    (∀ j,a.h'.natAbs.Coprime ((rightWindow g n r a J).residue j)) := by
  have kp := Int.natAbs_pos.mpr (kNonzero g n r)
  refine ⟨?_,?_⟩
  · exact windowUnit kp a.F a.h r.q a.x (fun t => t.val) _ a.hpos r.qpos (widthPos g n g.b a.bpos _) I unit₁
  · exact windowUnit kp a.F' a.h' r.q a.y (fun t => slopePower g n*t.val) _ a.h'pos r.qpos
      (widthPos g n g.B a.Bpos _) J unit₂

/-- The fifth-source residual on both actual coordinates. The first bound
uses the original uniform tags. The next two use the actual Cartesian
point counts and the original observed divided values, respectively. -/
theorem native (grh : CharacterAbel.GRH) (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r) (_form : FieldForm g n r a)
    (K b : ℕ) (_Kp : 0<K) (_split : r.k.natAbs=K*b)
    (_cop₁ : a.h.natAbs.Coprime K) (_cop₂ : a.h'.natAbs.Coprime K)
    (_supp₁ : PhysicalPhases.supportedOn b a.h.natAbs) (_supp₂ : PhysicalPhases.supportedOn b a.h'.natAbs)
    (_unit₁ : a.h.natAbs.Coprime a.x.natAbs) (_unit₂ : a.h'.natAbs.Coprime a.y.natAbs)
    (I : leftInterval g n r a) (J : rightInterval g n r a)
    (L : PhaseSide N c (leftWindow g n r a I) a.h.natAbs)
    (V : PhaseSide N c (rightWindow g n r a J) a.h'.natAbs) (E₁ E₂ : ℝ),
    energy K (L.profile ρ K)≤E₁ → energy K (V.profile ρ K)≤E₂ →
    let k := r.k.natAbs
    let kp := Int.natAbs_pos.mpr (kNonzero g n r)
    let X := ((leftWindow g n r a I).side kp).points
    let Y := ((rightWindow g n r a J).side kp).points
    let u (j : ℕ) := |average (X j) (L.residual ρ)*average (Y j) (V.residual ρ)|
    let w (j : ℕ) := ((X j).card:ℝ)*(Y j).card
    let bound := (sqrt E₁+L.error)*(sqrt E₂+V.error)
    let P := PhysicalCellCover.ground g n r a I J
    (∑ j∈range k,u j)/(k:ℝ)≤bound ∧
    (∑ j∈range k,w j*u j)/(∑ j∈range k,w j)≤9*bound ∧
    |(∑ p∈P,CoefficientCellLaw.tests g n r a (L.residual ρ) (V.residual ρ) (point g n r p))/(P.card:ℝ)|≤9*bound := by
  filter_upwards [FifthPhaseDiscrepancy.physical grh ρ c ρ0 cp] with N phase
  intro g n r a form K b Kp split cop₁ cop₂ supp₁ supp₂ unit₁ unit₂ I J L V E₁ E₂ en₁ en₂ k kp X Y u w bound P
  let left := leftWindow g n r a I
  let right := rightWindow g n r a J
  let A := (a.x:ZMod K).val
  let B := ((-a.h:ℤ):ZMod K).val
  have det : K∣k := ⟨b,split⟩
  obtain ⟨step,keys⟩ := nativeKeys g n r a form K Kp det cop₁ I J
  have hp₁ : 0<a.h.natAbs := Int.natAbs_pos.mpr a.hpos.ne'
  have hp₂ : 0<a.h'.natAbs := Int.natAbs_pos.mpr a.h'pos.ne'
  obtain ⟨unitsLeft,unitsRight⟩ := nativeUnits g n r a I J unit₁ unit₂
  have project (h : ℕ) (side : Window k) (s : PhaseSide N c side h) (hp : 0<h)
      (cop : h.Coprime K) (supp : PhysicalPhases.supportedOn b h) (j : ℕ)
      (clean : h.Coprime (side.residue (Window.tag kp j))) :
      |average ((side.side kp).points j) (s.residual ρ)-s.profile ρ K ((side.residue (Window.tag kp j)).gcd K)|
        ≤s.error := by
    have lp := (Nat.mul_pos (by decide : 0<2) side.pp).trans_le side.wide
    have estimate := phase s.y s.x side.len h k K b (side.residue (Window.tag kp j)) s.d hp kp lp s.short
      split cop supp clean s.logLower s.smallM s.largeLen s.mesh s.density
    change |average (ProgressionSieve.progression (s.x+1) side.len (h*k) _) (s.residual ρ)-s.profile ρ K _|≤s.error at estimate
    rw [←s.start,←s.period] at estimate
    exact estimate
  have leftErr (j) (hj : j∈range k) :
      |average (X j) (L.residual ρ)-L.profile ρ K (SignedPhases.key A B K j)|≤L.error := by
    rw [←(keys j hj).1]
    exact project _ left L hp₁ cop₁ supp₁ j (unitsLeft _)
  have rightErr (j) (hj : j∈range k) :
      |average (Y j) (V.residual ρ)-V.profile ρ K (SignedPhases.key A B K j)|≤V.error := by
    rw [←(keys j hj).2]
    exact project _ right V hp₂ cop₂ supp₂ j (unitsRight _)
  have leftPositive : 0≤L.error := mul_nonneg ((exp_pos _).le.trans L.density) (exp_pos _).le
  have rightPositive : 0≤V.error := mul_nonneg ((exp_pos _).le.trans V.density) (exp_pos _).le
  have uniform := uniformResidual A B K k Kp kp det step (fun j => average (X j) (L.residual ρ))
    (fun j => average (Y j) (V.residual ρ)) (L.profile ρ K) (V.profile ρ K) L.error V.error E₁ E₂
    leftPositive rightPositive leftErr rightErr en₁ en₂
  obtain ⟨weighted,actual⟩ := weightedPoints kp left right (L.residual ρ) (V.residual ρ) bound uniform
  refine ⟨uniform,weighted,?_⟩
  have obs (p : Tags g n r) :
      PhysicalSignedCell.F left right (L.residual ρ) (V.residual ρ) p =
        CoefficientCellLaw.tests g n r a (L.residual ρ) (V.residual ρ) (point g n r p) :=
    (CoefficientCellLaw.matched g n r a I J (L.residual ρ) (V.residual ρ) p).2
  change |(∑ p∈P,PhysicalSignedCell.F left right (L.residual ρ) (V.residual ρ) p)/(P.card:ℝ)|≤_ at actual
  simpa only [obs] using actual

/-- The square-root expression supplied by `native` at the fitted energy
exponent, before the Cartesian phase cardinality factor. -/
theorem fittedProduct (d₁ d₂ r : ℝ) (d₁0 : 0≤d₁) (d₂0 : 0≤d₂) (r0 : 0≤r) :
    (sqrt (d₁^2*exp (-(79*r)))+d₁*exp (-(80*r)))*
      (sqrt (d₂^2*exp (-(79*r)))+d₂*exp (-(80*r))) ≤ 4*d₁*d₂*exp (-(79*r)) := by
  let e := exp (-(79*r)/2)
  have small : exp (-(80*r))≤e := exp_le_exp.mpr (by change -(80*r)≤ -(79*r)/2;linarith only [r0])
  have sqrtExp : sqrt (exp (-(79*r)))=e := by
    rw [sqrt_eq_rpow,rpow_def_of_pos (exp_pos _),log_exp]
    congr 1
    change -(79*r)*(1/2)= -(79*r)/2
    ring
  have side (d : ℝ) (d0 : 0≤d) : sqrt (d^2*exp (-(79*r)))+d*exp (-(80*r))≤2*d*e := by
    rw [sqrt_mul (sq_nonneg d),sqrt_sq d0,sqrtExp]
    linarith only [mul_le_mul_of_nonneg_left small d0]
  calc
    _ ≤ (2*d₁*e)*(2*d₂*e) := mul_le_mul (side d₁ d₁0) (side d₂ d₂0) (by positivity) (by positivity)
    _ = 4*d₁*d₂*(e*e) := by ring
    _ = _ := by
      dsimp only [e]
      rw [←exp_add]
      congr 2
      ring

/-- Unsigned residual mass for Gaussian oscillation. The bound retains the
full-content density scale of the source cell. -/
theorem unsignedPhase (grh : CharacterAbel.GRH) (ρ c : ℝ) : ∀ᶠ N : ℕ in atTop,
    ∀ k K b h : ℕ, ∀ (kp : 0<k), 0<h → k=K*b → h.Coprime K → PhysicalPhases.supportedOn b h →
    ∀ (w : Window k) (s : PhaseSide N c w h) (M : ℝ),
    (∀ t, ContentProjection.mean (ContentProjection.cell s.x w.len h)
       (fun n => n.gcd K) (ScalarPopulations.ordinary s.y) t≤M) →
    ∀ j, h.Coprime (w.residue (Window.tag kp j)) →
    average ((w.side kp).points j) (fun n => |s.residual ρ n|)≤M+3*s.d := by
  filter_upwards [FifthPhaseDiscrepancy.ordinary grh,geometry] with N phase geo
  intro k K b h kp hp split cop supp w s M cap j unit
  let P := (w.side kp).points j
  let f := ScalarPopulations.ordinary s.y
  let v := FifthPhaseDiscrepancy.clippedOrdinary N ρ s.y s.x w.len h s.d
  let a := w.residue (Window.tag kp j)
  let F := CellPeriods.fibre s.x w.len h K (a.gcd K)
  have lp := (Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide
  have aBound := phase s.y s.x w.len (h*k) a s.d (Nat.mul_pos hp kp) lp s.short
    s.logLower s.smallM s.largeLen s.density
  have eq : pool (s.x+1) w.len (h*k) (a.gcd (h*k))=F := by
    rw [PhysicalPhases.content split supp unit]
    exact PhysicalPhases.poolIsFibre _ _ _ _ _ _ _ split cop supp (Nat.gcd_dvd_right _ _)
  change |average (ProgressionSieve.progression (s.x+1) w.len (h*k) a) f-
    average (pool (s.x+1) w.len (h*k) (a.gcd (h*k))) f|≤_ at aBound
  rw [eq,←s.start,←s.period] at aBound
  change |average P f-average F f|≤_ at aBound
  have fCap : average F f≤M := cap (a.gcd K)
  have d0 : 0≤s.d := (exp_pos _).le.trans s.density
  have r0 : 0≤R N := rpow_nonneg (zero_le_one.trans geo.1) _
  have tame : exp (-(80*R N))≤1 := exp_le_one_iff.mpr (by linarith only [r0])
  have half : 0≤s.d/2 := div_nonneg d0 (by norm_num)
  have fx : average P f≤M+s.d/2 := by
    linarith only [(abs_le.mp aBound).2,fCap,mul_le_mul_of_nonneg_left tame half]
  have vCap : average P v≤2*s.d :=
    PhysicalPhaseBudget.cap P v (mul_nonneg (by norm_num) d0) (fun _ => min_le_right _ _)
  have raw : average P (fun n => |s.residual ρ n|)≤average P f+average P v := by
    rw [show average P f+average P v=average P (fun n => f n+v n) by simp only [average,sum_add_distrib,add_div]]
    apply PhysicalPhaseBudget.mono
    intro n
    have f0 : 0≤f n := (PhysicalSignedPhase.Test.ordinary.unit n).1
    have v0 : 0≤v n := PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ d0 _
    exact (abs_sub (f n) (v n)).trans_eq (by rw [abs_of_nonneg f0,abs_of_nonneg v0])
  exact raw.trans (by linarith only [fx,vCap,d0])

/-- Gaussian weighting takes a separate unsigned phase bound and a true
pointwise weight-oscillation bound, rather than using a uniform-tag weight. -/
theorem gaussian {k : ℕ} (kp : 0<k) (l r : Window k) (f g : ℕ→ℝ) (γ τ A M₁ M₂ base ε : ℝ)
    (basePos : 0<base) (ε0 : 0≤ε) (small : ε<1) (M₁0 : 0≤M₁)
    (unsigned₁ : ∀ j∈range k, average ((l.side kp).points j) (fun n => |f n|)≤M₁)
    (unsigned₂ : ∀ j∈range k, average ((r.side kp).points j) (fun n => |g n|)≤M₂)
    (close : ∀ p∈SignedCellTransport.Domain kp l r,
      |GaussianCells.weight γ τ ((l.side kp).coordinate p.2.1) ((r.side kp).coordinate p.2.2)/base-1|≤ε) :
    let P := SignedCellTransport.points kp l r
    let W := PhysicalSignedCell.G l r γ τ
    let F := PhysicalSignedCell.F l r f g
    |(∑ p∈P,F p)/(P.card:ℝ)|≤A →
    |∑ p∈P,W p*F p|≤((A+ε*(M₁*M₂))/(1-ε))*(∑ p∈P,W p) := by
  intro P _W F signed
  apply PhysicalSignedCell.localSum kp l r γ τ f g
  let Q := SignedCellTransport.Domain kp l r
  let nonempty := GaussianCells.cellInhabited k kp (l.side kp) (r.side kp)
  let p := GaussianCells.equalWeight Q nonempty
  let read (z : GaussianCells.Point) := f z.2.1*g z.2.2
  let weight (z : GaussianCells.Point) := GaussianCells.weight γ τ ((l.side kp).coordinate z.2.1) ((r.side kp).coordinate z.2.2)
  change |p.mean (fun z => weight z*read z)/p.mean weight|≤_
  have equality : p.mean read=(∑ z∈P,F z)/(P.card:ℝ) := by
    have unweighted : p.mean read=(∑ z∈Q,read z)/(Q.card:ℝ) := Law.uniform_tape _ nonempty _
    have card : P.card=Q.card := card_image_of_injOn (placeInjective kp l r)
    have sum : (∑ z∈P,F z)=∑ z∈Q,read z := by
      change (∑ z∈SignedCellTransport.points kp l r,F z)=_
      rw [SignedCellTransport.points,sum_image (placeInjective kp l r)]
      exact sum_congr rfl (PhysicalSignedCell.observations kp l r f g)
    rwa [card,sum]
  have unsigned : p.mean (fun z => |read z|)≤M₁*M₂ :=
    GaussianCells.absProduct _ _ _ nonempty f g M₁0 unsigned₁ unsigned₂
  have trueSigned : |p.mean read|≤A := equality ▸ signed
  exact GaussianCells.tiltedMean p read weight basePos ε0 small trueSigned unsigned close

/-- Checkable geometric price for the oscillation on the signed grid. -/
theorem gaussianFromSpread {k : ℕ} (kp : 0<k) (l r : Window k) (f g : ℕ→ℝ)
    (γ τ R δ A M₁ M₂ : ℝ) (pr : |γ|≤1) (tp : 0<τ) (t1 : τ≤1) (M₁0 : 0≤M₁)
    (unsigned₁ : ∀ j∈range k, average ((l.side kp).points j) (fun n => |f n|)≤M₁)
    (unsigned₂ : ∀ j∈range k, average ((r.side kp).points j) (fun n => |g n|)≤M₂)
    (spread₁ : PhysicalArithmeticRectangle.spread l≤δ) (spread₂ : PhysicalArithmeticRectangle.spread r≤δ)
    (radius₁ : |PhysicalArithmeticRectangle.coordStart kp l|+δ≤R)
    (radius₂ : |PhysicalArithmeticRectangle.coordStart kp r|+δ≤R) :
    let P := SignedCellTransport.points kp l r
    let W := PhysicalSignedCell.G l r γ τ
    let F := PhysicalSignedCell.F l r f g
    let ε := 2*(Real.pi*(10*R*δ/τ^2))
    ε<1 → |(∑ p∈P,F p)/(P.card:ℝ)|≤A →
    |∑ p∈P,W p*F p|≤((A+ε*(M₁*M₂))/(1-ε))*(∑ p∈P,W p) := by
  intro P W F ε small signed
  let x₀ := PhysicalArithmeticRectangle.coordStart kp l
  let y₀ := PhysicalArithmeticRectangle.coordStart kp r
  let C := 10*R*δ/τ^2
  have δ0 : 0≤δ := (div_nonneg (Nat.cast_nonneg _) l.wp.le).trans spread₁
  have r0 : 0≤R := (add_nonneg (abs_nonneg _) δ0).trans radius₁
  have ε0 : 0≤ε := by dsimp only [ε];positivity
  have limit : Real.pi*C≤1 := by change 2*(Real.pi*C)<1 at small;linarith only [small]
  have coord (w : Window k) (spread : PhysicalArithmeticRectangle.spread w≤δ)
      (radius : |PhysicalArithmeticRectangle.coordStart kp w|+δ≤R)
      (j n : ℕ) (mem : n∈(w.side kp).points j) :
      |(w.side kp).coordinate n|≤R ∧ |(w.side kp).coordinate n-PhysicalArithmeticRectangle.coordStart kp w|≤δ := by
    have var := (PhysicalArithmeticRectangle.variation kp w j n mem).trans spread
    have tri := abs_sub_le ((w.side kp).coordinate n) (PhysicalArithmeticRectangle.coordStart kp w) 0
    simp only [sub_zero] at tri
    exact ⟨by linarith only [tri,var,radius],var⟩
  apply gaussian kp l r f g γ τ A M₁ M₂ (GaussianCells.weight γ τ x₀ y₀) ε
    (exp_pos _) ε0 small M₁0 unsigned₁ unsigned₂ _ signed
  intro z hz
  obtain ⟨mem₁,mem₂⟩ := mem_product.mp (mem_sigma.mp hz).2
  obtain ⟨bound₁,dist₁⟩ := coord l spread₁ radius₁ z.1 z.2.1 mem₁
  obtain ⟨bound₂,dist₂⟩ := coord r spread₂ radius₂ z.1 z.2.2 mem₂
  have q : |GaussianCells.Q γ τ ((l.side kp).coordinate z.2.1) ((r.side kp).coordinate z.2.2)-
      GaussianCells.Q γ τ x₀ y₀|≤C :=
    GaussianCells.oscillation _ _ _ _ _ _ _ _ pr tp t1 bound₁ bound₂
      (by dsimp only [x₀];linarith only [radius₁,δ0]) (by dsimp only [y₀];linarith only [radius₂,δ0]) dist₁ dist₂
  exact GaussianCells.weightClose q limit

/-- The oscillating Gaussian weight on the same genuine rectangle and
divided evaluations as in `native`. A scalar full-content bound supplies
the unsigned mass in each coordinate. -/
theorem nativeGaussian (grh : CharacterAbel.GRH) (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r) (_form : FieldForm g n r a)
    (K b : ℕ) (_Kp : 0<K) (_split : r.k.natAbs=K*b)
    (_cop₁ : a.h.natAbs.Coprime K) (_cop₂ : a.h'.natAbs.Coprime K)
    (_supp₁ : PhysicalPhases.supportedOn b a.h.natAbs) (_supp₂ : PhysicalPhases.supportedOn b a.h'.natAbs)
    (_unit₁ : a.h.natAbs.Coprime a.x.natAbs) (_unit₂ : a.h'.natAbs.Coprime a.y.natAbs)
    (I : leftInterval g n r a) (J : rightInterval g n r a)
    (L : PhaseSide N c (leftWindow g n r a I) a.h.natAbs)
    (V : PhaseSide N c (rightWindow g n r a J) a.h'.natAbs) (E₁ E₂ M₁ M₂ Ro δ : ℝ),
    energy K (L.profile ρ K)≤E₁ → energy K (V.profile ρ K)≤E₂ →
    (∀ t, ContentProjection.mean (ContentProjection.cell L.x I.len a.h.natAbs)
       (fun n => n.gcd K) (ScalarPopulations.ordinary L.y) t≤M₁) →
    (∀ t, ContentProjection.mean (ContentProjection.cell V.x J.len a.h'.natAbs)
       (fun n => n.gcd K) (ScalarPopulations.ordinary V.y) t≤M₂) →
    let kp := Int.natAbs_pos.mpr (kNonzero g n r)
    let l := leftWindow g n r a I
    let y := rightWindow g n r a J
    let ε := 2*(Real.pi*(10*Ro*δ/(sinAngle g n)^2))
    let A := 9*((sqrt E₁+L.error)*(sqrt E₂+V.error))
    PhysicalArithmeticRectangle.spread l≤δ → PhysicalArithmeticRectangle.spread y≤δ →
    |PhysicalArithmeticRectangle.coordStart kp l|+δ≤Ro → |PhysicalArithmeticRectangle.coordStart kp y|+δ≤Ro →
    ε<1 →
    let P := PhysicalCellCover.ground g n r a I J
    let W := PhysicalCoefficientGrid.weight g n r a
    let F := CoefficientCellLaw.tests g n r a (L.residual ρ) (V.residual ρ)
    |(∑ p∈P,W p*F (point g n r p))/(∑ p∈P,W p)|
      ≤(A+ε*((M₁+3*L.d)*(M₂+3*V.d)))/(1-ε) := by
  filter_upwards [native grh ρ c ρ0 cp,unsignedPhase grh ρ c] with N nc ub
  intro g n r a form K b Kp split cop₁ cop₂ supp₁ supp₂ unit₁ unit₂ I J L V E₁ E₂ M₁ M₂ Ro δ
    en₁ en₂ cap₁ cap₂ kp l y ε A spread₁ spread₂ radius₁ radius₂ small P W F
  obtain ⟨units₁,units₂⟩ := nativeUnits g n r a I J unit₁ unit₂
  have hp₁ := Int.natAbs_pos.mpr a.hpos.ne'
  have hp₂ := Int.natAbs_pos.mpr a.h'pos.ne'
  have lu (j) (_ : j∈range r.k.natAbs) :=
    ub _ K b a.h.natAbs kp hp₁ split cop₁ supp₁ l L M₁ cap₁ j (units₁ _)
  have ru (j) (_ : j∈range r.k.natAbs) :=
    ub _ K b a.h'.natAbs kp hp₂ split cop₂ supp₂ y V M₂ cap₂ j (units₂ _)
  have positive : 0≤M₁+3*L.d := (PhysicalPhaseBudget.positive ((l.side kp).points 0) _
    (fun n => abs_nonneg (L.residual ρ n))).trans (lu 0 (mem_range.mpr kp))
  have angle := PhysicalPairOmission.angles (g := g) (n := n)
  have corrBound : |corr g n|≤1 := abs_le.mpr
    ⟨by nlinarith only [angle.2,sq_nonneg (sinAngle g n)],by nlinarith only [angle.2,sq_nonneg (sinAngle g n)]⟩
  have sinBound : sinAngle g n≤1 := by nlinarith only [angle.2,sq_nonneg (corr g n)]
  have signed := (nc g n r a form K b Kp split cop₁ cop₂ supp₁ supp₂ unit₁ unit₂ I J L V E₁ E₂ en₁ en₂).2.2
  have copyWeight (p : Tags g n r) :
      PhysicalSignedCell.G l y (corr g n) (sinAngle g n) p = W p :=
    (CoefficientCellLaw.matched g n r a I J (L.residual ρ) (V.residual ρ) p).1
  have copyTest (p : Tags g n r) :
      PhysicalSignedCell.F l y (L.residual ρ) (V.residual ρ) p = F (point g n r p) :=
    (CoefficientCellLaw.matched g n r a I J (L.residual ρ) (V.residual ρ) p).2
  have physicalSigned : |(∑ p∈P,PhysicalSignedCell.F l y (L.residual ρ) (V.residual ρ) p)/(P.card:ℝ)|≤A := by
    simpa only [copyTest,F,A] using! signed
  have weighted := gaussianFromSpread kp l y (L.residual ρ) (V.residual ρ)
    (corr g n) (sinAngle g n) Ro δ A (M₁+3*L.d) (M₂+3*V.d) corrBound angle.1 sinBound
    positive lu ru spread₁ spread₂ radius₁ radius₂ small physicalSigned
  simp only [copyWeight,copyTest] at weighted
  have nonempty : P.Nonempty := (GaussianCells.cellInhabited r.k.natAbs kp (l.side kp) (y.side kp)).image _
  have massPos : 0<∑ p∈P,W p := by
    apply sum_pos _ nonempty
    intro p _
    change 0<W p
    rw [←copyWeight p]
    exact exp_pos _
  rw [abs_div,abs_of_pos massPos]
  apply (div_le_iff₀ massPos).mpr
  simpa only [P,PhysicalCellCover.ground,l,y,ε] using! weighted

end FifthSignedRectangle

#print axioms FifthSignedRectangle.uniformResidual
#print axioms FifthSignedRectangle.nativeContent
#print axioms FifthSignedRectangle.weightedPoints
#print axioms FifthSignedRectangle.native
#print axioms FifthSignedRectangle.fittedProduct
#print axioms FifthSignedRectangle.unsignedPhase
#print axioms FifthSignedRectangle.gaussianFromSpread
#print axioms FifthSignedRectangle.nativeGaussian
