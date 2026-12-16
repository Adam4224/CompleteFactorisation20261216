module

public import AllAnglePointCount
public import PhysicalPositiveLaw

@[expose] public section

/-! Astra 6.2. Both reflected central-row bounds on one physical
coefficient draw, with inner width sin(angle) times its marginal
width. The thin angle price below contains no unproved count. -/
noncomputable section
namespace AllAngleGaussianField
open Finset Real FibreWeights GaussianMarginals PhysicalCoefficientGrid PhysicalCoefficientLaw
open CoefficientPhaseLattice CoefficientRectangles BinaryCoefficientLaw CoefficientCellLaw PhysicalCellCover
open PhysicalCentralRows PhysicalPhases PhysicalPointTest PhysicalSignedPhase AllAnglePointCount
open GaussianPair GaussianFibres GaussianSlice
open scoped BigOperators Classical

structure Setup {e : ℕ} (o : Request e) (T C : ℝ) (P₀ h k : ℕ) (v : ℤ)
    (M : Mesh) (c R A : ℝ) where
  K : ℕ
  b : ℕ
  X : ℕ
  G : ℝ
  γ : ℝ
  hp : 0<h
  kp : 0<K
  mp : 0<h*k
  split : k=K*b
  cop : h.Coprime K
  supported : supportedOn b h
  size : 2*(h*k)≤length (R*M.width)
  positive : 0<X
  fits : 4*(length (R*M.width):ℝ)≤X
  budget : 2*(X:ℝ)*((2^e:ℕ):ℝ)*(K:ℝ)/length (R*M.width)≤G
  parameters : ready o T P₀ h K X (length (R*M.width)) G γ
  unit : ∀s : ℤ,s=1 ∨ s= -1 → h.Coprime (residue (s*v) (h*k))
  price :
    let d := R*M.width
    let l := length d
    let m := h*k
    2*(3*(l:ℝ)/(2*(m:ℝ))+2)*cap o h K X G γ+discrepancy (test o) C m (start c d) l+
      discrepancy (test o) C m (start (-c) d) l≤M.scale*A

theorem central (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃T C : ℝ,∃P₀ : ℕ,0≤C ∧ ∀(e h k : ℕ) (o : Request e) (v : ℤ) (M : Mesh) (c R A : ℝ),
    64≤e → (S : Setup o T C P₀ h k v M c R A) →
    (∀i : ℤ,pos M.origin M.step i=(PhysicalCentralRows.physical v (h*k) i:ℝ)) →
    (∑i∈M.central c R,(test o).read (PhysicalCentralRows.physical v (h*k) i).natAbs)≤M.scale*A := by
  obtain ⟨T,C,P₀,cz,rows⟩ := AllAnglePointCount.row rh grh
  refine ⟨T,C,P₀,cz,?_⟩
  intro e h k o v M c R A wide S eq
  have box (i) (hi : i∈M.central c R) := (windowIff M.step_pos i).mp hi
  exact (rows _ _ _ _ _ _ o v (M.central c R) c (R*M.width) S.G S.γ wide S.hp S.kp S.mp S.size
    S.split S.cop S.supported S.positive S.fits S.budget S.parameters
    (fun i hi => by simpa only [←eq i] using box i hi) S.unit).trans S.price

theorem fromRH (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃T C : ℝ,∃P₀ : ℕ,0≤C ∧ ∀(g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (e e' : ℕ) (o : Request e) (o' : Request e') (R A B : ℝ),64≤e → 64≤e' → 0≤R → 0≤A → 0≤B →
    let τ := sinAngle g n
    let ρ := corr g n
    let τp := (PhysicalPairOmission.angles g n).1
    let z := PhysicalPairOmission.zeroTag g n r
    ∀(ax : thetaError (1*(X g n r a z).width/(X g n r a z).step)≤1/2)
     (ay : thetaError (τ*(Y g n r a z).width/(Y g n r a z).step)≤1/2),
    (∀t : Fin r.k.natAbs,let x := X g n r a t
      let M := x.mesh 1 zero_lt_one ax
      Setup o T C P₀ a.h.natAbs r.k.natAbs (a.x-a.h*(t.val:ℤ)) M x.center R A) →
    (∀t : Fin r.k.natAbs,let x := X g n r a t
      let y := Y g n r a t
      let M := x.mesh 1 zero_lt_one ax
      let V := y.mesh τ τp ay
      ∀i∈M.central x.center R,Setup o' T C P₀ a.h'.natAbs r.k.natAbs (a.y-a.h'*(slopePower g n*(t.val:ℤ))) V (centre x y ρ i) R B) →
    |conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r)
      (tests g n r a (test o).read (test o').read)|≤
      ((1+err g)^n/(1-err g)^n)*(4*((A+4*tail R)*(B+4*tail R)+8*tail R)) := by
  obtain ⟨T,C,P₀,cz,rows⟩ := central rh grh
  refine ⟨T,C,P₀,cz,?_⟩
  intro g n r a e e' o o' R A B wide wide' rz az bz τ ρ τp z ax ay outer inner
  apply PhysicalPositiveLaw.fromCentral g n r a _ _ (test o).unit (test o').unit rz az bz ax ay
  · intro t x M
    exact rows _ _ _ _ _ M _ _ _ wide (outer t) (fun i => (position g n r a (t,i,0)).1)
  · intro t x y M V i hi
    exact rows _ _ _ _ _ V _ _ _ wide' (inner t i hi) (fun j => (position g n r a (t,0,j)).2)

end AllAngleGaussianField
#print axioms AllAngleGaussianField.fromRH
