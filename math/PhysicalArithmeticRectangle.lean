module

public import PhysicalCommonContent
public import PhysicalPhaseBudget

@[expose] public section

/-! Astra 6.2. A signed physical rectangle for two actual smoothness
tests, starting at the Dirichlet zero hypothesis. -/
noncomputable section
namespace PhysicalArithmeticRectangle
open Finset PhysicalPhaseBudget PhysicalSignedPhase PhysicalPhases CoefficientCellLaw PhysicalCommonContent
open SignedCellTransport PhysicalCoefficientGrid PhysicalSignedCell BinaryCoefficientLaw CoefficientPhaseLattice
open CoefficientRectangles ContentProjection
open scoped Classical BigOperators

structure Bounds {k : ℕ} (w : Window k) (h K y : ℕ) where
  x : ℕ
  start : w.start=x+1
  step : w.period=h*k
  b : ℕ
  split : k=K*b
  cop : h.Coprime K
  supported : supportedOn b h
  unit : ∀t,h.Coprime (w.residue t)
  z : ℕ
  U : ℕ
  order : ℕ
  o : Test y
  c : ℝ
  M : ℝ
  cz : 0≤c
  Mz : 0≤M
  τ : ℝ
  L : ℝ
  tp : 0<τ
  ts : τ≤1/2
  scale : τ*Real.log (2*(z:ℝ))≤L
  full : ∀t,mean (cell x w.len h) (fun n => n.gcd K) o.read t≤M

namespace Bounds
variable {k h K y : ℕ} {w : Window k} (b : Bounds w h K y)
def eps := 2*(UniformPattern.error b.z b.order w.period b.U w.len b.τ b.L+(w.period:ℝ)/w.len)
def residual := PhysicalPhaseBudget.residual b.o b.x w.len h b.z b.U b.c
def profile (t : ℕ) := mean (cell b.x w.len h) (fun n => n.gcd K) b.residual t
def error (C : ℝ) := price b.o C b.M b.c b.eps w.period b.x w.len
def energy := (∑t∈K.divisors,((K/t).totient:ℝ)*(b.profile t)^2)/(K:ℝ)
def peak := b.M+2*b.c
def absolute (C : ℝ) := b.M+6*b.c+b.error C

theorem source (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(k h K y : ℕ) (kp : 0<k)
    (w : Window k) (b : Bounds w h K y),0≤b.eps → b.eps<1 → ∀j,
    let t := (w.residue (Window.tag kp j)).gcd K
    let P := (w.side kp).points j
    |PhasePooling.average P b.residual-b.profile t|≤b.error C ∧ |b.profile t|≤b.peak ∧
      PhasePooling.average P (fun n => |b.residual n|)≤b.absolute C := by
  obtain ⟨C,cz,ar⟩ := fromGRH grh
  refine ⟨C,cz,?_⟩
  intro k h K y kp w b ez small j t P
  have pos : 0<h*k := b.step ▸ w.pp
  have wide : 2*(h*k)≤w.len := b.step ▸ w.wide
  let r := w.residue (Window.tag kp j)
  have left := ar y b.x w.len h k K b.b r b.z b.U b.order b.o b.M b.c b.τ b.L b.Mz b.cz pos wide b.split b.cop
    b.supported (b.unit _) b.tp b.ts b.scale
  dsimp only at left
  rw [←b.step] at left
  have yes := left ez small (b.full t)
  have eq : P=ProgressionSieve.progression (b.x+1) w.len w.period r := by change ProgressionSieve.progression w.start _ _ _=_;rw [b.start];rfl
  rw [eq];exact yes
end Bounds

def coordStart {k : ℕ} (kp : 0<k) (w : Window k) := (w.side kp).coordinate w.start
def spread {k : ℕ} (w : Window k) := (w.len:ℝ)/w.width

theorem variation {k : ℕ} (kp : 0<k) (w : Window k) (j n : ℕ) (mem : n∈(w.side kp).points j) :
    |(w.side kp).coordinate n-coordStart kp w|≤spread w := by
  have ⟨low,high⟩ := mem_Ico.mp (mem_filter.mp mem).1
  have le : (w.start:ℝ)≤n := by exact_mod_cast low
  have hi : (n:ℝ)≤(w.start:ℝ)+w.len := by exact_mod_cast high.le
  have unit := congrArg (fun a : ℤ => (a:ℝ)) w.unit
  push_cast at unit
  have ab : |(w.sign:ℝ)|=1 := by rw [←Real.sqrt_sq_eq_abs,pow_two,unit,Real.sqrt_one]
  change |((w.sign:ℝ)*n-w.center)/w.width-((w.sign:ℝ)*w.start-w.center)/w.width|≤(w.len:ℝ)/w.width
  rw [←sub_div,show (w.sign:ℝ)*n-w.center-((w.sign:ℝ)*w.start-w.center)=(w.sign:ℝ)*((n:ℝ)-w.start) by ring,
    abs_div,abs_mul,ab,one_mul,abs_of_pos w.wp,abs_of_nonneg (sub_nonneg.mpr le)]
  exact div_le_div_of_nonneg_right (by linarith only [hi]) w.wp.le

set_option maxHeartbeats 1500000 in
theorem actual (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(g : Geometry) (n : ℕ) (r : Root g n)
    (a : Input g n r) (form : FieldForm g n r a) (K y₁ y₂ : ℕ) (kp : 0<K) (kd : K∣r.k.natAbs)
    (I : leftInterval g n r a) (J : rightInterval g n r a)
    (b : Bounds (leftWindow g n r a I) a.h.natAbs K y₁) (d : Bounds (rightWindow g n r a J) a.h'.natAbs K y₂)
    (R δ : ℝ),
    let kpos := Int.natAbs_pos.mpr (kNonzero g n r)
    let x := leftWindow g n r a I
    let y := rightWindow g n r a J
    let u := b.error C
    let v := d.error C
    let η := 2*(Real.pi*(10*R*δ/(sinAngle g n)^2))
    let S := 9*(Real.sqrt b.energy*Real.sqrt d.energy+u*d.peak+b.peak*v+u*v)
    0≤b.eps → b.eps<1 → 0≤d.eps → d.eps<1 → η<1 →
    spread x≤δ → spread y≤δ → |coordStart kpos x|+δ≤R → |coordStart kpos y|+δ≤R →
    let H := PhysicalCellCover.ground g n r a I J
    let W := weight g n r a
    let f := tests g n r a b.residual d.residual
    |∑p∈H,W p*f (point g n r p)|≤((S+η*(b.absolute C*d.absolute C))/(1-η))*∑p∈H,W p := by
  obtain ⟨C,cz,estimate⟩ := Bounds.source grh
  refine ⟨C,cz,?_⟩
  intro g n r a form K y₁ y₂ kp kd I J b d R δ kpos x y u v η S e₁ s₁ e₂ s₂ small xs ys xr yr H W f
  let A := (a.x:ZMod K).val
  let B := ((-a.h:ℤ):ZMod K).val
  let key := SignedPhases.key A B K
  have parts (j) := phases g n r a form K kd kp b.cop I J (Window.tag kpos j)
  have tag (j) (hj : j∈range r.k.natAbs) : (Window.tag kpos j).val=j := Nat.mod_eq_of_lt (mem_range.mp hj)
  have left (j) (_hj : j∈range r.k.natAbs) := estimate _ _ _ _ kpos x b e₁ s₁ j
  have right (j) (_hj : j∈range r.k.natAbs) := estimate _ _ _ _ kpos y d e₂ s₂ j
  have lc (j) (hj : j∈range r.k.natAbs) :
      |PhasePooling.average ((x.side kpos).points j) b.residual-b.profile (key j)|≤u ∧ |b.profile (key j)|≤b.peak := by
    have eq := (parts j).2.1
    rw [tag j hj] at eq
    change (x.residue (Window.tag kpos j)).gcd K=key j at eq
    rw [←eq];exact ⟨(left j hj).1,(left j hj).2.1⟩
  have rc (j) (hj : j∈range r.k.natAbs) :
      |PhasePooling.average ((y.side kpos).points j) d.residual-d.profile (key j)|≤v ∧ |d.profile (key j)|≤d.peak := by
    have eq := (parts j).2.2
    rw [tag j hj] at eq
    change (y.residue (Window.tag kpos j)).gcd K=key j at eq
    rw [←eq];exact ⟨(right j hj).1,(right j hj).2.1⟩
  have lm (j) (hj : j∈range r.k.natAbs) := (left j hj).2.2
  have rm (j) (hj : j∈range r.k.natAbs) := (right j hj).2.2
  have δz := (div_nonneg (Nat.cast_nonneg x.len) x.wp.le).trans xs
  have bd (w : Window r.k.natAbs) (sw : spread w≤δ) (wr : |coordStart kpos w|+δ≤R) (j m : ℕ)
      (mem : m∈(w.side kpos).points j) :
      |(w.side kpos).coordinate m|≤R ∧ |(w.side kpos).coordinate m-coordStart kpos w|≤δ := by
    have mv := (variation kpos w j m mem).trans sw
    refine ⟨?_,mv⟩
    have e := abs_sub_le ((w.side kpos).coordinate m) (coordStart kpos w) 0
    simp only [sub_zero] at e
    linarith only [e,mv,wr]
  have lz : 0≤b.absolute C := (PhysicalPhaseBudget.positive _ _ (fun z => abs_nonneg (b.residual z))).trans (lm 0 (mem_range.mpr kpos))
  have angles := PhysicalPairOmission.angles g n
  have pr : |corr g n|≤1 := abs_le.mpr ⟨by nlinarith only [angles.2,sq_nonneg (sinAngle g n)],by nlinarith only [angles.2,sq_nonneg (sinAngle g n)]⟩
  have s1 : sinAngle g n≤1 := by nlinarith only [angles.2,sq_nonneg (corr g n)]
  have result := signed kpos x y (corr g n) (sinAngle g n) A B K kp kd (parts 0).1 b.residual d.residual b.profile d.profile
    u v b.peak d.peak (b.absolute C) (d.absolute C) R δ (coordStart kpos x) (coordStart kpos y)
    pr angles.1 s1 (by linarith only [xr,δz]) (by linarith only [yr,δz]) lz small lc rc lm rm
    (fun j _ m hm => bd x xs xr j m hm) (fun j _ m hm => bd y ys yr j m hm)
  have copyWeight (p : Tags g n r) :
      PhysicalSignedCell.G x y (corr g n) (sinAngle g n) p = W p :=
    (matched g n r a I J b.residual d.residual p).1
  have copyTest (p : Tags g n r) :
      PhysicalSignedCell.F x y b.residual d.residual p = f (point g n r p) :=
    (matched g n r a I J b.residual d.residual p).2
  simp only [copyWeight,copyTest] at result
  simpa only [H,PhysicalCellCover.ground,x,y,S,η,Bounds.energy] using! result

end PhysicalArithmeticRectangle
#print axioms PhysicalArithmeticRectangle.actual
