module

public import CoefficientRectangles
public import GaussianMarginals

@[expose] public section

/-! Astra 6.2. Exact positive physical mesh, centre and scale on every
phase of the divided evaluations of one field. -/
noncomputable section
namespace PhysicalCoefficientGrid
open CoefficientPhaseLattice CoefficientRectangles BinaryCoefficientLaw GaussianMarginals EvaluationPlane CoefficientFibres
open scoped Classical BigOperators

structure Input (g : Geometry) (n : ℕ) (r : Root g n) where
  bpos : 0<g.b
  Bpos : 0<g.B
  F : ℤ
  F' : ℤ
  h : ℤ
  h' : ℤ
  hpos : 0<h
  h'pos : 0<h'
  x : ℤ
  y : ℤ
  base₁ : F-h*left g n r.base=r.q*x
  base₂ : F'-h'*right g n r.base=r.q*y

def axis (F h q x phase : ℤ) (K : ℕ) (v : ℝ) (hp : 0<h) (qp : 0<q) (Kp : 0<K) (vp : 0<v) : Axis where
  center := (F:ℝ)/(q:ℝ)
  origin := (x:ℝ)-(h:ℝ)*(phase:ℝ)
  step := (h:ℝ)*(K:ℝ)
  width := (h:ℝ)*v/(q:ℝ)
  wp := div_pos (mul_pos (Int.cast_pos.mpr hp) vp) (Int.cast_pos.mpr qp)
  sp := mul_pos (Int.cast_pos.mpr hp) (Nat.cast_pos.mpr Kp)

theorem axisCoordinate (F h q x j t : ℤ) (K : ℕ) (v : ℝ) (hp : 0<h) (qp : 0<q) (Kp : 0<K) (vp : 0<v)
    (base : F-h*j=q*x) (i : ℤ) :
    coord (axis F h q x t K v hp qp Kp vp) i= -((j:ℝ)+(q:ℝ)*((t:ℝ)-(K:ℝ)*(i:ℝ)))/v := by
  have hr : (h:ℝ)≠0 := Int.cast_ne_zero.mpr hp.ne'
  have qr : (q:ℝ)≠0 := Int.cast_ne_zero.mpr qp.ne'
  have b : (F:ℝ)-(h:ℝ)*(j:ℝ)=(q:ℝ)*(x:ℝ) := by exact_mod_cast base
  have baseCast : (F:ℝ)=(h:ℝ)*(j:ℝ)+(q:ℝ)*(x:ℝ) := by linarith only [b]
  unfold coord GaussianSlice.pos axis
  rw [baseCast]
  field_simp [hr,qr,vp.ne'] <;> ring

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
def l := row (n+2) ((g.a:ℝ)/g.b)
def l' := row (n+2) ((g.A:ℝ)/g.B)
def corr := correlation (l g n) (l' g n)
def sinAngle := sine (l g n) (l' g n)
def width (b : ℤ) (t : ℝ) := g.σ*(b:ℝ)^(n+1)*‖row (n+2) t‖

theorem widthPos (b : ℤ) (bp : 0<b) (t : ℝ) : 0<width g n b t :=
  mul_pos (mul_pos (zero_lt_one.trans_le g.σlarge) (pow_pos (Int.cast_pos.mpr bp) _)) (norm_pos_iff.mpr (rowNonzero _ _))

def X (t : Fin r.k.natAbs) := axis a.F a.h r.q a.x t.val r.k.natAbs (width g n g.b ((g.a:ℝ)/g.b))
    a.hpos r.qpos (Int.natAbs_pos.mpr (kNonzero g n r)) (widthPos _ _ _ a.bpos _)
def Y (t : Fin r.k.natAbs) := axis a.F' a.h' r.q a.y (slopePower g n*t.val) r.k.natAbs (width g n g.B ((g.A:ℝ)/g.B))
    a.h'pos r.qpos (Int.natAbs_pos.mpr (kNonzero g n r)) (widthPos _ _ _ a.Bpos _)
def weight (p : Tags g n r) := joint (X g n r a p.1) (Y g n r a p.1) (corr g n) (sinAngle g n) p.2

def scale := KernelSmoothing.scaleProduct g.σ (column n ((pairPolynomial g.a g.b g.A g.B).map (Int.castRingHom ℝ)))

theorem coordOne (p : Tags g n r) : coord (X g n r a p.1) p.2.1 =
    -(((point g n r p).1:ℝ)/‖l g n‖/g.σ) := by
  rw [X,axisCoordinate _ _ _ _ (left g n r.base) _ _ _ _ _ _ _ a.base₁]
  change _= -(((((leftAt g n r (CoefficientRectangles.index _ r.k p).1:ℤ):ℚ)/(g.b:ℚ)^(n+1):ℚ):ℝ)/‖l g n‖/g.σ)
  simp only [leftAt,CoefficientRectangles.index,width,l];push_cast
  have kab : (r.k.natAbs:ℝ)=|(r.k:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [kab]
  have b0 : (g.b:ℝ)≠0 := Int.cast_ne_zero.mpr g.hb
  field_simp [b0,norm_ne_zero_iff.mpr (rowNonzero n ((g.a:ℝ)/g.b)),(zero_lt_one.trans_le g.σlarge).ne']

theorem coordTwo (p : Tags g n r) : coord (Y g n r a p.1) p.2.2 =
    -(((point g n r p).2:ℝ)/‖l' g n‖/g.σ) := by
  rw [Y,axisCoordinate _ _ _ _ (right g n r.base) _ _ _ _ _ _ _ a.base₂]
  change _= -(((((rightAt g n r (CoefficientRectangles.index _ r.k p):ℤ):ℚ)/(g.B:ℚ)^(n+1):ℚ):ℝ)/‖l' g n‖/g.σ)
  simp only [rightAt,rightIndex,width,l'];push_cast
  have kab : (r.k.natAbs:ℝ)=|(r.k:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [kab]
  have b0 : (g.B:ℝ)≠0 := Int.cast_ne_zero.mpr g.hB
  field_simp [b0,norm_ne_zero_iff.mpr (rowNonzero n ((g.A:ℝ)/g.B)),(zero_lt_one.trans_le g.σlarge).ne']

private theorem weight_neg (ρ τ u v : ℝ) :
    GaussianCells.weight ρ τ u v = GaussianCells.weight ρ τ (-u) (-v) := by
  unfold GaussianCells.weight GaussianCells.Q
  congr 1
  ring

theorem planeMass (p : Tags g n r) : plane g n (point g n r p)=scale g n*weight g n r a p := by
  have mem := (Set.ext_iff.mp (CoefficientRectangles.support g n r) _).mpr (Set.mem_range_self p)
  rw [plane,if_pos mem.1]
  change _=scale g n*GaussianCells.weight (corr g n) (sinAngle g n) (coord (X g n r a p.1) p.2.1) (coord (Y g n r a p.1) p.2.2)
  rw [coordOne,coordTwo]
  change scale g n * GaussianCells.weight (corr g n) (sinAngle g n) _ _ = _
  exact congrArg (scale g n * ·) (weight_neg (corr g n) (sinAngle g n) _ _)

end PhysicalCoefficientGrid
#print axioms PhysicalCoefficientGrid.planeMass
