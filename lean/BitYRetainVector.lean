module

public import BitYRetainSigned
public import BitYRetainGaussScalar

@[expose] public section

/-! Polynomial-time arithmetic on pairs of coordinates. In particular,
integer actions on the quadratic ring are two binary multiplications.
Package a merge's two inputs before evaluating the coordinate formulas. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open BitYRetainGauss (vector)
open PrivateProductHNF PrivateIdealBasis
variable {d : S → ℤ} {x y : ∀ s, Zsqrtd (d s)} {z : S → ℤ}

structure Vec (e : S → T) (w : S → ℕ) (x : ∀ s, Zsqrtd (d s)) : Prop where
  real : Small w (fun s => (x s).re.natAbs.size)
  imag : Small w (fun s => (x s).im.natAbs.size)
  fast : Fast e w (fun s => vector (x s))

namespace Vec

theorem of_coords (a : Signed e w (fun s => (x s).re))
    (b : Signed e w (fun s => (x s).im)) : Vec e w x :=
  ⟨a.width,b.width,a.fast.pair (b.fast.pair (.const .nil))⟩

theorem re (a : Vec e w x) : Signed e w (fun s => (x s).re) :=
  ⟨a.real,Fast.left (y:=fun s => .pair (integer (x s).im) .nil) a.fast⟩

theorem im (a : Vec e w x) : Signed e w (fun s => (x s).im) :=
  ⟨a.imag,Fast.left (y:=fun _ => .nil) (Fast.right (x:=fun s => integer (x s).re) a.fast)⟩

theorem zero : Vec e w (fun s => (0 : Zsqrtd (d s))) :=
  of_coords (.const 0) (.const 0)

theorem add (a : Vec e w x) (b : Vec e w y) :
    Vec e w (fun s => x s + y s) :=
  of_coords (a.re.add b.re) (a.im.add b.im)

theorem sub (a : Vec e w x) (b : Vec e w y) :
    Vec e w (fun s => x s - y s) := by
  apply of_coords
  · simpa only [Zsqrtd.re_sub] using a.re.sub b.re
  · simpa only [Zsqrtd.im_sub] using a.im.sub b.im

theorem mul (a : Vec e w x) (b : Vec e w y) (hd : Signed e w d) :
    Vec e w (fun s => x s * y s) :=
  of_coords ((a.re.mul b.re).add ((hd.mul a.im).mul b.im))
    ((a.re.mul b.im).add (a.im.mul b.re))

theorem smul (a : Vec e w x) (k : Signed e w z) :
    Vec e w (fun s => z s • x s) := by
  apply of_coords
  · simpa using k.mul a.re
  · simpa using k.mul a.im

theorem shift (a : Vec e w x) (b : Vec e w y) :
    Vec e w (fun s => subtract (x s) (y s)) :=
  b.sub (a.smul (quotient b.im a.im))

def coord (i : Bool) {D : ℤ} : Zsqrtd D →ₗ[ℤ] ℤ :=
  if i then imagCoord else realCoord

theorem pick (a : Vec e w x) (i : Bool) :
    Signed e w (fun s => coord i (x s)) := by
  cases i
  · exact a.re
  · exact a.im

theorem joined (a : Vec e w x) (b : Vec e w y) (i : Bool) :
    Vec e w (fun s => merge (coord i) (x s) (y s)) := by
  let v := fun s => T.pair (vector (x s)) (vector (y s))
  have h : Fast v w (fun s => T.pair (vector (x s)) (vector (y s))) := .input
  have p : Vec v w x := ⟨a.real,a.imag,h.left⟩
  have q : Vec v w y := ⟨b.real,b.imag,h.right⟩
  have r := (p.smul (coeffA (p.pick i) (q.pick i))).add
    (q.smul (coeffB (p.pick i) (q.pick i)))
  exact ⟨r.real,r.imag,Fast.bind id (a.fast.pair b.fast) r.fast⟩

end Vec
end BitYGauss
#print axioms BitYGauss.Vec.joined
