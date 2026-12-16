module

public import CoefficientCellLaw

@[expose] public section

/-! Astra 6.2. Disjoint integer rectangles exhaust the retained part of
the actual root-conditioned plane. The four omitted probabilities and the
coefficient tilt are paid once on the original normalized law. -/
noncomputable section
namespace PhysicalCellCover
open Finset SignedCellTransport CoefficientCellLaw PhysicalCoefficientGrid CoefficientPhaseLattice
open CoefficientRectangles BinaryCoefficientLaw PhysicalCoefficientLaw PhysicalSignedCell
open GaussianMarginals GaussianFibres
open scoped Classical BigOperators

theorem boundary {k : ℕ} (kp : 0<k) (w : Window k) (j n : ℕ) (inW : n∈(w.side kp).points j) :
    (w.start:ℤ)≤w.sign*w.position (Window.tag kp j) (w.index (Window.tag kp j) n) ∧
    w.sign*w.position (Window.tag kp j) (w.index (Window.tag kp j) n)<((w.start+w.len:ℕ):ℤ) := by
  rw [w.recovered kp j n inW,←mul_assoc,w.unit,one_mul]
  have h := mem_Ico.mp (mem_filter.mp inW).1
  exact ⟨Int.ofNat_le.mpr h.1,Int.ofNat_lt.mpr h.2⟩

theorem inBox {k : ℕ} (kp : 0<k) (x y : Window k) (p : Fin k×(ℤ×ℤ)) :
    p∈points kp x y ↔
    (x.start:ℤ)≤x.sign*x.position p.1 p.2.1 ∧ x.sign*x.position p.1 p.2.1<((x.start+x.len:ℕ):ℤ) ∧
    (y.start:ℤ)≤y.sign*y.position p.1 p.2.2 ∧ y.sign*y.position p.1 p.2.2<((y.start+y.len:ℕ):ℤ) := by
  constructor
  · rintro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨A,B⟩ := mem_product.mp (mem_sigma.mp hz).2
    exact ⟨(boundary kp x _ _ A).1,(boundary kp x _ _ A).2,boundary kp y _ _ B⟩
  · rintro ⟨a,b,c,d⟩;exact contains kp x y p.1 p.2.1 p.2.2 a b c d

def member {m : ℕ} (I : Interval m) (z : ℤ) :=
  (I.start:ℤ)≤I.sign*z ∧ I.sign*z<((I.start+I.len:ℕ):ℤ)

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
def xval (p : Tags g n r) := a.x-a.h*(p.1.val:ℤ)+((a.h.natAbs*r.k.natAbs:ℕ):ℤ)*p.2.1
def yval (p : Tags g n r) := a.y-a.h'*(slopePower g n*(p.1.val:ℤ))+((a.h'.natAbs*r.k.natAbs:ℕ):ℤ)*p.2.2
def ground (I : leftInterval g n r a) (J : rightInterval g n r a) :=
  points (Int.natAbs_pos.mpr (kNonzero g n r)) (leftWindow g n r a I) (rightWindow g n r a J)

theorem groundIff (I : leftInterval g n r a) (J : rightInterval g n r a) (p : Tags g n r) :
    p∈ground g n r a I J ↔ member I (xval g n r a p) ∧ member J (yval g n r a p) := by
  unfold ground;rw [inBox];exact and_assoc.symm

theorem position (p : Tags g n r) :
    GaussianSlice.pos (X g n r a p.1).origin (X g n r a p.1).step p.2.1=(xval g n r a p:ℝ) ∧
    GaussianSlice.pos (Y g n r a p.1).origin (Y g n r a p.1).step p.2.2=(yval g n r a p:ℝ) := by
  unfold GaussianSlice.pos X Y axis xval yval
  push_cast
  constructor <;> simp only [Nat.cast_natAbs,Int.cast_abs,
    abs_of_pos (Int.cast_pos.mpr a.hpos : 0<(a.h:ℝ)),
    abs_of_pos (Int.cast_pos.mpr a.h'pos : 0<(a.h':ℝ))]

def retained (axis : Axis) (R L : ℝ) (z : ℤ) := L< |(z:ℝ)| ∧ |(z:ℝ)-axis.center|≤R*axis.width

theorem integrate {ι : Type*} (I : Finset ι) (l : ι → leftInterval g n r a) (v : ι → rightInterval g n r a)
    (f f' : ℕ→ℝ) (small : ∀k,|f k|≤1) (small' : ∀k,|f' k|≤1)
    (disjoint : ∀i∈I,∀j∈I,i≠j → ∀ z z' : ℤ,member (l i) z → member (v i) z' →
      member (l j) z → member (v j) z' → False)
    {R L₁ L₂ ε : ℝ} (rz : 0≤R) (lz : 0≤L₁) (vz : 0≤L₂) (ez : 0≤ε) :
    let x := X g n r a (PhysicalPairOmission.zeroTag g n r)
    let y := Y g n r a (PhysicalPairOmission.zeroTag g n r)
    let τ := sinAngle g n
    let H i := ground g n r a (l i) (v i)
    (∀ z z' : ℤ,retained x R L₁ z → retained y R L₂ z' → ∃i∈I,member (l i) z ∧ member (v i) z') →
    thetaError (1*x.width/x.step)≤1/2 → thetaError (τ*y.width/y.step)≤1/2 →
    thetaError (τ*x.width/x.step)≤1/2 → thetaError (1*y.width/y.step)≤1/2 →
    (∀i∈I,let A := leftWindow g n r a (l i)
          let B := rightWindow g n r a (v i)
          let w := G A B (corr g n) τ
          |∑p∈H i,w p*F A B f f' p|≤ε*∑p∈H i,w p) →
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r) (tests g n r a f f')|≤
      ε+(64*GaussianSlice.tail R+8*(x.step+2*L₁)/x.width+8*(y.step+2*L₂)/y.width)+
      ((1+err g)^n/(1-err g)^n-1) := by
  intro x y τ H cover ax ay bx by₀ cell
  have dis : (I:Set ι).PairwiseDisjoint H := by
    intro i hi j hj neq;apply Finset.disjoint_left.mpr
    intro p hp hq
    have v1 := (groundIff g n r a _ _ p).mp hp
    have v2 := (groundIff g n r a _ _ p).mp hq
    exact disjoint i hi j hj neq _ _ v1.1 v1.2 v2.1 v2.2
  apply assembled g n r a I H dis _ (fun j => by
    unfold tests;rw [abs_mul];exact (mul_le_mul (small _) (small' _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) ez
  · intro i hi
    let A := leftWindow g n r a (l i)
    let B := rightWindow g n r a (v i)
    let w := G A B (corr g n) (sinAngle g n)
    have match_eq (p : Tags g n r) : w p = weight g n r a p ∧
        F A B f f' p = tests g n r a f f' (point g n r p) :=
      matched g n r a (l i) (v i) f f' p
    have signed : (∑ p∈H i,w p*F A B f f' p) =
        ∑ p∈H i,weight g n r a p*tests g n r a f f' (point g n r p) :=
      sum_congr rfl (fun p _ => congrArg₂ (· * ·) (match_eq p).1 (match_eq p).2)
    have mass : (∑ p∈H i,w p) = ∑ p∈H i,weight g n r a p :=
      sum_congr rfl (fun p _ => (match_eq p).1)
    have localSum : |∑ p∈H i,w p*F A B f f' p| ≤ ε*∑ p∈H i,w p := cell i hi
    rwa [signed,mass] at localSum
  · have sf := facts g n r a
    apply PhysicalPairOmission.complement _ (fun _ => (Real.exp_pos _).le) sf.1 sf.2 _ _ _ (PhysicalPairOmission.omitted g n r a R L₁ L₂ rz lz vz ax ay bx by₀)
    intro p absent;by_contra good
    change ¬(_ ∨ _) at good
    have pos := position g n r a p
    have all : (¬R*x.width< |(xval g n r a p:ℝ)-x.center| ∧ ¬R*y.width< |(yval g n r a p:ℝ)-y.center|) ∧
        (¬ |(xval g n r a p:ℝ)|≤L₁ ∧ ¬ |(yval g n r a p:ℝ)|≤L₂) := by
      change ¬((_ ∨ _) ∨ (_ ∨ _)) at good
      have xWidth : (X g n r a p.1).width = x.width := rfl
      have yWidth : (Y g n r a p.1).width = y.width := rfl
      have xCentre : (X g n r a p.1).center = x.center := rfl
      have yCentre : (Y g n r a p.1).center = y.center := rfl
      simpa only [not_or,PhysicalGaussianTails.left,PhysicalGaussianTails.right,
        PhysicalGaussianTails.outside,PhysicalGaussianTails.small,Set.mem_setOf_eq,
        pos.1,pos.2,xWidth,yWidth,xCentre,yCentre] using good
    obtain ⟨i,hi,hs⟩ := cover _ _ ⟨lt_of_not_ge all.2.1,le_of_not_gt all.1.1⟩ ⟨lt_of_not_ge all.2.2,le_of_not_gt all.1.2⟩
    exact absent (mem_biUnion.mpr ⟨i,hi,(groundIff g n r a _ _ p).mpr hs⟩)

end PhysicalCellCover
#print axioms PhysicalCellCover.integrate
