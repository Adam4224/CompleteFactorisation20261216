module

public import QuadraticIdeals
public import ConcretePrivateComparison

@[expose] public section

/-! Astra 6.2. Read the local multiplier from an oriented basis of the
actual product ideal. All three integer coefficients are computed.
The witness can be verified by an integral ideal equality before
dividing by the determinant. -/
namespace ConcretePrivateMultiplier
open QuadraticIdeals

def index {d : ℤ} (z w : Zsqrtd d) := z.re*w.im-z.im*w.re
def norm {d : ℤ} (z : Zsqrtd d) := z.re*z.re-d*z.im*z.im
def dot {d : ℤ} (z w : Zsqrtd d) := z.re*w.re-d*z.im*w.im
def leading {d : ℤ} (z w : Zsqrtd d) := norm z / index z w
def middle {d : ℤ} (z w : Zsqrtd d) := dot z w / index z w
def pair {d : ℤ} (z w : Zsqrtd d) : Ideal (Zsqrtd d) := Ideal.span {z} ⊔ Ideal.span {w}

theorem conjugateProducts {d : ℤ} (z w : Zsqrtd d) :
    star z*z=(norm z:Zsqrtd d) ∧
    star z*w=(⟨dot z w,index z w⟩:Zsqrtd d) := by
  constructor
  · ext <;> simp [norm] <;> ring
  · ext <;> simp [dot,index] <;> ring

theorem exact {d : ℤ} (z w : Zsqrtd d) (hn : index z w∣norm z) (ht : index z w∣dot z w) :
    Ideal.span {star z} * pair z w =
      Ideal.span {(index z w:Zsqrtd d)} * pair (leading z w:Zsqrtd d) (shift d (middle z w)) := by
  have h1 : index z w*leading z w=norm z:=by
    rw [leading,mul_comm,Int.ediv_mul_cancel hn]
  have h2 : index z w*middle z w=dot z w:=by
    rw [middle,mul_comm,Int.ediv_mul_cancel ht]
  obtain ⟨eq1,eq2⟩:=conjugateProducts z w
  have left : star z*z=(index z w:Zsqrtd d)*(leading z w:Zsqrtd d) := by
    rw [eq1,←Int.cast_mul,h1]
  have right : star z*w=(index z w:Zsqrtd d)*(shift d (middle z w)) := by
    rw [eq2]
    ext <;> simp [shift,h2]
  simp only [pair,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,left,right]

end ConcretePrivateMultiplier
set_option linter.hashCommand false in
#print axioms ConcretePrivateMultiplier.exact
