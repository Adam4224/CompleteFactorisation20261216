module

public import PositiveGaussianCell
public import PhysicalPointTest
public import PhysicalArithmeticRectangle

@[expose] public section

/-! Astra 6.2. The positive two-point inequality on a retained rectangle
of the actual coefficient lattice. Both complete bands may force the
same prime. The only interface conditions are size and congruence data. -/
noncomputable section
namespace PositiveRetainedRectangle
open Finset Real PhysicalPointTest PhysicalSignedPhase PhysicalPhases
open PhysicalArithmeticRectangle PhysicalCommonContent BinaryCoefficientLaw CoefficientPhaseLattice
open SignedCellTransport PhysicalCoefficientGrid CoefficientCellLaw CoefficientRectangles
open ContentProjection FibreMomentPrice
open scoped BigOperators Classical

structure Cell {k : ℕ} (w : Window k) (h K e : ℕ) where
  x : ℕ
  start : w.start=x+1
  positive : 0<x
  step : w.period=h*k
  b : ℕ
  split : k=K*b
  cop : h.Coprime K
  supported : supportedOn b h
  unit : ∀t,h.Coprime (w.residue t)
  ask : Request e
  radius : ℝ
  angle : ℝ
  trim : ℝ
  debt : ℝ
  endpoint : ((x+w.len:ℕ):ℝ)≤radius
  angleOne : 1≤angle
  length : log radius-trim-log angle≤log (w.len:ℝ)
  saving : 33*log ((w.period:ℝ)*angle)-15*log radius+
    15*log (PhysicalProgressionMargin.parent (test ask):ℝ)+32*trim≤ -32*debt

namespace Cell
variable {k h K e : ℕ} {w : Window k} (b : Cell w h K e)
def profile := mean (cell b.x w.len h) (fun n => n.gcd K) (test b.ask).read
def error (C : ℝ) := 4*C*exp (-b.debt)+4*(w.period:ℝ)/w.len

theorem phase (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(k h K e : ℕ) (kp : 0<k)
    (w : Window k) (b : Cell w h K e) (j : ℕ),
    let t := (w.residue (Window.tag kp j)).gcd K
    |PhasePooling.average ((w.side kp).points j) (test b.ask).read-b.profile t|≤b.error C ∧
       |b.profile t|≤1 := by
  obtain ⟨C,cz,actual⟩ := PositivePhaseDeviation.between grh
  refine ⟨C,cz,?_⟩
  intro k h K e kp w b j t
  let a := w.residue (Window.tag kp j)
  have mp : 0<h*k := b.step ▸ w.pp
  have wide : 2*(h*k)≤w.len := b.step ▸ w.wide
  have ar := actual b.x w.len h k K b.b a (2^e) (test b.ask) b.radius b.angle b.trim b.debt
    mp wide b.split b.cop b.supported (b.unit _) b.endpoint b.angleOne b.length (b.step ▸ b.saving)
  have eq : (w.side kp).points j=ProgressionSieve.progression (b.x+1) w.len w.period a := by
    change ProgressionSieve.progression w.start _ _ _=_;rw [b.start];rfl
  rw [eq,b.step]
  refine ⟨?_,?_⟩
  · dsimp only [error];rw [b.step];exact ar
  let F := CellPeriods.fibre b.x w.len h K t
  have z : 0≤b.profile t := div_nonneg (sum_nonneg (fun n _ => ((test b.ask).unit n).1)) (Nat.cast_nonneg _)
  rw [abs_of_nonneg z]
  exact PhysicalPhaseBudget.cap F (test b.ask).read zero_le_one (fun n => ((test b.ask).unit n).2)
end Cell

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A₀ : ℝ) :
    ∃v₀ C : ℝ,∃P₀ d₀ : ℕ,0≤C ∧ ∀(g : Geometry) (n : ℕ) (r : Root g n)
    (a : Input g n r) (form : FieldForm g n r a) (K e₁ e₂ : ℕ) (kp : 0<K) (kd : K∣r.k.natAbs)
    (I : leftInterval g n r a) (J : rightInterval g n r a)
    (b : Cell (leftWindow g n r a I) a.h.natAbs K e₁) (s : Cell (rightWindow g n r a J) a.h'.natAbs K e₂)
    (d : ℕ) (γ R δ : ℝ),
    let kpos := Int.natAbs_pos.mpr (kNonzero g n r)
    let x := leftWindow g n r a I
    let y := rightWindow g n r a J
    let u := b.error C
    let w := s.error C
    let c := ref b.ask b.x a.h.natAbs
    let c' := ref s.ask s.x a.h'.natAbs
    d₀≤d → 3≤d → g.width≤(2:ℝ)^(d^3) → 64≤e₁ → 64≤e₂ → 0<γ → γ≤1/2 → γ≤A₀/(d:ℝ) →
    (d:ℝ)^24≤((2^e₁:ℕ):ℝ) → (d:ℝ)^24≤((2^e₂:ℕ):ℝ) →
    eligible b.ask v₀ γ P₀ d b.x x.len a.h.natAbs K →
    eligible s.ask v₀ γ P₀ d s.x y.len a.h'.natAbs K →
    2*(Real.pi*(10*R*δ/(sinAngle g n)^2))≤1/2 →
    spread x≤δ → spread y≤δ → |coordStart kpos x|+δ≤R → |coordStart kpos y|+δ≤R →
    let H := PhysicalCellCover.ground g n r a I J
    let W := PhysicalCoefficientGrid.weight g n r a
    let f := tests g n r a (test b.ask).read (test s.ask).read
    |∑p∈H,W p*f (point g n r p)|≤27*(256*c*c'+u+w+u*w)*∑p∈H,W p := by
  obtain ⟨v₀,P₀,d₀,source⟩ := PhysicalPointTest.uniform rh grh A₀
  obtain ⟨C,cz,dev⟩ := Cell.phase grh
  refine ⟨v₀,C,P₀,d₀,cz,?_⟩
  intro g n r a form K e₁ e₂ kp kd I J b s d γ R δ kpos x y u w c c' old d3 width e1 e2 gp gs tilt y1 y2 xb yb half xs ys xr yr H W f
  let A := (a.x:ZMod K).val
  let B := ((-a.h:ℤ):ZMod K).val
  let key := SignedPhases.key A B K
  have parts (j) := phases g n r a form K kd kp b.cop I J (Window.tag kpos j)
  have tag (j) (hj : j∈range r.k.natAbs) : (Window.tag kpos j).val=j := Nat.mod_eq_of_lt (mem_range.mp hj)
  have lc (j) (hj : j∈range r.k.natAbs) :
      |PhasePooling.average ((x.side kpos).points j) (test b.ask).read-b.profile (key j)|≤u ∧ |b.profile (key j)|≤1 := by
    have eq := (parts j).2.1;rw [tag j hj] at eq
    change (x.residue (Window.tag kpos j)).gcd K=key j at eq
    rw [←eq];exact dev _ _ _ _ kpos x b j
  have rc (j) (hj : j∈range r.k.natAbs) :
      |PhasePooling.average ((y.side kpos).points j) (test s.ask).read-s.profile (key j)|≤w ∧ |s.profile (key j)|≤1 := by
    have eq := (parts j).2.2;rw [tag j hj] at eq
    change (y.residue (Window.tag kpos j)).gcd K=key j at eq
    rw [←eq];exact dev _ _ _ _ kpos y s j
  have δz := (div_nonneg (Nat.cast_nonneg x.len) x.wp.le).trans xs
  have bd (v : Window r.k.natAbs) (sw : spread v≤δ) (vr : |coordStart kpos v|+δ≤R) (j m : ℕ)
      (mem : m∈(v.side kpos).points j) :
      |(v.side kpos).coordinate m|≤R ∧ |(v.side kpos).coordinate m-coordStart kpos v|≤δ := by
    have mv := (variation kpos v j m mem).trans sw
    refine ⟨?_,mv⟩
    have e := abs_sub_le ((v.side kpos).coordinate m) (coordStart kpos v) 0
    simp only [sub_zero] at e
    linarith only [e,mv,vr]
  have angles := PhysicalPairOmission.angles g n
  have pr : |corr g n|≤1 := abs_le.mpr ⟨by nlinarith only [angles.2,sq_nonneg (sinAngle g n)],by nlinarith only [angles.2,sq_nonneg (sinAngle g n)]⟩
  have s1 : sinAngle g n≤1 := by nlinarith only [angles.2,sq_nonneg (corr g n)]
  have grid := PositiveGaussianCell.estimate A B K r.k.natAbs kp kpos kd (parts 0).1 (x.side kpos) (y.side kpos)
    (test b.ask).read (test s.ask).read b.profile s.profile u w (corr g n) (sinAngle g n)
    R δ (coordStart kpos x) (coordStart kpos y) pr angles.1 s1 (by linarith only [xr,δz]) (by linarith only [yr,δz])
    (fun n => ((test b.ask).unit n).1) (fun n => ((test s.ask).unit n).1) half lc rc
    (fun j _ m hm => bd x xs xr j m hm) (fun j _ m hm => bd y ys yr j m hm)
  have bits : (K.size:ℝ)≤(d:ℝ)^4 := by exact_mod_cast PhysicalDeterminantMoment.determinantSize g n r kd d3 width
  have getRoot {E c : ℝ} (cz : 0≤c) (bd : E≤256*c^2) : sqrt E≤16*c :=
    (Real.sqrt_le_left (by positivity)).mpr (bd.trans_eq (by ring))
  have dk := Nat.le_of_dvd kpos kd
  have leftWide : 2*(a.h.natAbs*K)≤x.len :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left a.h.natAbs dk)).trans I.wide
  have rightWide : 2*(a.h'.natAbs*K)≤y.len :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left a.h'.natAbs dk)).trans J.wide
  have lx := source d old e₁ b.x x.len a.h.natAbs K b.ask γ e1 b.positive (Int.natAbs_pos.mpr a.hpos.ne') kp b.cop
    leftWide gp gs bits tilt y1 xb
  have ry := source d old e₂ s.x y.len a.h'.natAbs K s.ask γ e2 s.positive (Int.natAbs_pos.mpr a.h'pos.ne') kp s.cop
    rightWide gp gs bits tilt y2 yb
  have cz1 : 0≤c := refNonneg _ _ _
  have cz2 : 0≤c' := refNonneg _ _ _
  have prod := mul_le_mul (getRoot cz1 lx) (getRoot cz2 ry) (Real.sqrt_nonneg _) (by positivity)
  have cost : 3*(9*(sqrt (squareMean K b.profile)*sqrt (squareMean K s.profile)+u+w+u*w))≤
      27*(256*c*c'+u+w+u*w) := by
    change sqrt (squareMean K b.profile)*sqrt (squareMean K s.profile)≤16*c*(16*c') at prod
    nlinarith only [prod]
  have result := PhysicalSignedCell.localSum kpos x y (corr g n) (sinAngle g n)
    (test b.ask).read (test s.ask).read _ (grid.trans cost)
  have copyWeight (p : Tags g n r) :
      PhysicalSignedCell.G x y (corr g n) (sinAngle g n) p = W p :=
    (matched g n r a I J (test b.ask).read (test s.ask).read p).1
  have copyTest (p : Tags g n r) :
      PhysicalSignedCell.F x y (test b.ask).read (test s.ask).read p = f (point g n r p) :=
    (matched g n r a I J (test b.ask).read (test s.ask).read p).2
  simp only [copyWeight,copyTest] at result
  simpa only [H,PhysicalCellCover.ground,x,y] using! result

end PositiveRetainedRectangle
#print axioms PositiveRetainedRectangle.actual
