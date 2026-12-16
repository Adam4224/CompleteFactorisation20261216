module

public import PhysicalSignedCell
public import PhysicalPairOmission

@[expose] public section

/-! Astra 6.2. Physical signed rectangles and both actual divided
integer observations on the original common-field coefficient tape. -/
noncomputable section
namespace CoefficientCellLaw
open SignedCellTransport PhysicalCoefficientGrid CoefficientPhaseLattice CoefficientRectangles
open BinaryCoefficientLaw GaussianMarginals PhysicalSignedCell
open scoped Classical BigOperators

structure Interval (m : ℕ) where
  start : ℕ
  len : ℕ
  wide : 2*m≤len
  sign : ℤ
  unit : sign*sign=1

def window {K : ℕ} (Kp : 0<K) (F h q x : ℤ) (phase : Fin K→ℤ) (v : ℝ)
    (hp : 0<h) (qp : 0<q) (vp : 0<v) (I : Interval (h.natAbs*K)) : Window K where
  origin := fun t => x-h*phase t
  period := h.natAbs*K
  pp := Nat.mul_pos (Int.natAbs_pos.mpr hp.ne') Kp
  start := I.start
  len := I.len
  wide := I.wide
  sign := I.sign
  unit := I.unit
  center := (F:ℝ)/(q:ℝ)
  width := (h:ℝ)*v/(q:ℝ)
  wp := div_pos (mul_pos (Int.cast_pos.mpr hp) vp) (Int.cast_pos.mpr qp)

theorem sameAxis {K : ℕ} (Kp : 0<K) (F h q x : ℤ) (phase : Fin K→ℤ) (v : ℝ)
    (hp : 0<h) (qp : 0<q) (vp : 0<v) (I : Interval (h.natAbs*K)) (t : Fin K) :
    (window Kp F h q x phase v hp qp vp I).axis t=axis F h q x (phase t) K v hp qp Kp vp := by
  unfold window Window.axis axis
  simp only [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr hp : 0<(h:ℝ)),
    Int.cast_sub,Int.cast_mul]

def observed (d : ℕ) (b F h q : ℤ) (u : ℚ) : ℕ := ((F-h*⌊(b:ℚ)^d*u⌋)/q).natAbs

theorem atInteger (d : ℕ) (b F h q x j t m : ℤ) (K : ℕ) (bn : b≠0) (qp : 0<q) (hp : 0<h)
    (base : F-h*j=q*x) :
    observed d b F h q (((j+q*(t-(K:ℤ)*m):ℤ):ℚ)/(b:ℚ)^d)=
      (x-h*t+((h.natAbs*K:ℕ):ℤ)*m).natAbs := by
  have b0 := pow_ne_zero d (Int.cast_ne_zero.mpr bn : (b:ℚ)≠0)
  unfold observed
  rw [mul_comm ((b:ℚ)^d),div_mul_cancel₀ _ b0,Int.floor_intCast]
  have eq : F-h*(j+q*(t-(K:ℤ)*m))=q*(x-h*t+((h.natAbs*K:ℕ):ℤ)*m) := by
    rw [Nat.cast_mul,Int.natCast_natAbs,abs_of_pos hp];linear_combination base
  rw [eq,Int.mul_ediv_cancel_left _ qp.ne']

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
abbrev leftInterval := Interval (a.h.natAbs*r.k.natAbs)
abbrev rightInterval := Interval (a.h'.natAbs*r.k.natAbs)
def leftWindow (I : leftInterval g n r a) := window (Int.natAbs_pos.mpr (kNonzero g n r)) a.F a.h r.q a.x
  (fun t => t.val) (width g n g.b ((g.a:ℝ)/g.b)) a.hpos r.qpos (widthPos _ _ _ a.bpos _) I
def rightWindow (I : rightInterval g n r a) := window (Int.natAbs_pos.mpr (kNonzero g n r)) a.F' a.h' r.q a.y
  (fun t => slopePower g n*t.val) (width g n g.B ((g.A:ℝ)/g.B)) a.h'pos r.qpos (widthPos _ _ _ a.Bpos _) I

def tests (f f' : ℕ→ℝ) (j : ℚ×ℚ) :=
  f (observed (n+1) g.b a.F a.h r.q j.1)*f' (observed (n+1) g.B a.F' a.h' r.q j.2)

theorem matched (I : leftInterval g n r a) (J : rightInterval g n r a) (f f' : ℕ→ℝ) (p : Tags g n r) :
    let l := leftWindow g n r a I
    let v := rightWindow g n r a J
    G l v (corr g n) (sinAngle g n) p=weight g n r a p ∧ F l v f f' p=tests g n r a f f' (point g n r p) := by
  intro l v
  constructor
  · change joint ((leftWindow g n r a I).axis p.1) ((rightWindow g n r a J).axis p.1) _ _ p.2=_
    unfold leftWindow rightWindow;rw [sameAxis,sameAxis];rfl
  · unfold tests
    have lval := atInteger (n+1) g.b a.F a.h r.q a.x (left g n r.base) (p.1.val:ℤ) p.2.1 r.k.natAbs g.hb r.qpos a.hpos a.base₁
    have rval := atInteger (n+1) g.B a.F' a.h' r.q a.y (right g n r.base) (slopePower g n*p.1.val) p.2.2 r.k.natAbs g.hB r.qpos a.h'pos a.base₂
    change _=f (observed _ _ _ _ _ ((leftAt g n r (index _ r.k p).1:ℚ)/_))*
      f' (observed _ _ _ _ _ ((rightAt g n r (index _ r.k p):ℚ)/_))
    unfold rightAt;rw [rightIndex]
    rw [show leftAt g n r (index (slopePower g n) r.k p).1=left g n r.base+r.q*((p.1.val:ℤ)-(r.k.natAbs:ℤ)*p.2.1) from rfl,lval,rval]
    rfl

end CoefficientCellLaw
#print axioms CoefficientCellLaw.matched
