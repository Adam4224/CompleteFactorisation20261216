module

public import BitYPreBezout
public import BitYPreAddShape

@[expose] public section

/-! Compose dense genus-two points by guarded Bézout and exact division. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseStep (Pair numerator compose)
open BitCantorDenseDegree (trim)
open BitCantorDenseDivision (divMod)
open BitCantorDenseEuclid (BezoutDense exactDivide threeBezout)

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem numerator_fast {f : ∀ s, Dense (ZMod (n s))} {a b : ∀ s, Pair (n s)}
    {z : ∀ s, BezoutDense (n s) × Dense (ZMod (n s))}
    (ctx : Modulus e w n) (f₀ : Vector e w n f)
    (au : Vector e w n (fun s => (a s).u)) (av : Vector e w n (fun s => (a s).v))
    (bu : Vector e w n (fun s => (b s).u)) (bv : Vector e w n (fun s => (b s).v))
    (u : Vector e w n (fun s => (z s).1.s)) (v : Vector e w n (fun s => (z s).1.t))
    (h : Vector e w n (fun s => (z s).2)) :
    Vector e w n (fun s => numerator (f s) (a s) (b s) (z s)) :=
  Vector.add ctx (Vector.add ctx (Vector.mul ctx (Vector.mul ctx u au) bv) (Vector.mul ctx (Vector.mul ctx v bu) av))
    (Vector.mul ctx h (Vector.add ctx (Vector.mul ctx av bv) f₀))

def composed {n : ℕ} (q r w : Dense (ZMod n)) : Pair n :=
  let u := trim (BitCantorDenseCoefficients.mul q r)
  ⟨u,trim (divMod w u).2⟩

theorem composed_fast {x y z : ∀ s, Dense (ZMod (n s))} (divide : DenseDivisionFast) (ctx : Modulus e w n)
    (p : Vector e w n x) (q : Vector e w n y) (r : Vector e w n z) :
    Fast e w (fun s => resultTree pointTree (.ok (composed (x s) (y s) (z s)))) := by
  have u := Vector.trim ctx (Vector.mul ctx p q)
  have v := Vector.trim ctx (Vector.remainder divide ctx r u)
  exact Fast.ok_tree (fun _ => pointTree) (u.fast.pair (v.fast.pair (Fast.const .nil)))

theorem compose_quotients {a b h d : ∀ s, Dense (ZMod (n s))} (divide : DenseDivisionFast) (ctx : Modulus e w n)
    (p : Vector e w n a) (q : Vector e w n b) (r : Vector e w n h) (s : Vector e w n d) :
    Fast e w (fun s => resultTree pointTree ((exactDivide (a s) (d s)).bind fun x =>
      (exactDivide (b s) (d s)).bind fun y =>
      (exactDivide (h s) (d s)).bind fun z => .ok (composed x y z))) := by
  apply exact_bind (fun _ => pointTree) divide ctx p s
  let i := fun t : QuotientInput a d => t.1.1
  let env := fun t : QuotientInput a d => T.pair (e (i t)) (denseTree t.1.2)
  have base : Fast env (w ∘ i) (e ∘ i) := Fast.input.left
  have m := ctx.rebase i base
  have q₁ := q.rebase i base
  have r₁ := r.rebase i base
  have s₁ := s.rebase i base
  have x₁ := exact_payload p s
  apply exact_bind (fun _ => pointTree) divide m q₁ s₁
  let j := fun t : QuotientInput (fun u => b (i u)) (fun u => d (i u)) => t.1.1
  let env₂ := fun t : QuotientInput (fun u => b (i u)) (fun u => d (i u)) => T.pair (env (j t)) (denseTree t.1.2)
  have base₂ : Fast env₂ (w ∘ i ∘ j) (env ∘ j) := Fast.input.left
  have m₂ := m.rebase j base₂
  have r₂ := r₁.rebase j base₂
  have s₂ := s₁.rebase j base₂
  have x₂ := x₁.rebase j base₂
  have y₂ := exact_payload q₁ s₁
  apply exact_bind (fun _ => pointTree) divide m₂ r₂ s₂
  let k := fun t : QuotientInput (fun u => h (i (j u))) (fun u => d (i (j u))) => t.1.1
  let env₃ := fun t : QuotientInput (fun u => h (i (j u))) (fun u => d (i (j u))) => T.pair (env₂ (k t)) (denseTree t.1.2)
  have base₃ : Fast env₃ (w ∘ i ∘ j ∘ k) (env₂ ∘ k) := Fast.input.left
  exact composed_fast divide (m₂.rebase k base₃) (x₂.rebase k base₃) (y₂.rebase k base₃) (exact_payload r₂ s₂)

theorem compose_fast {f : ∀ s, Dense (ZMod (n s))} {a b : ∀ s, Pair (n s)}
    (divide : DenseDivisionFast) (ctx : Modulus e w n) (f₀ : Vector e w n f)
    (au : Vector e w n (fun s => (a s).u)) (av : Vector e w n (fun s => (a s).v))
    (bu : Vector e w n (fun s => (b s).u)) (bv : Vector e w n (fun s => (b s).v)) :
    Fast e w (fun s => resultTree pointTree (compose (f s) (a s) (b s))) := by
  let r := fun s => threeBezout (a s).u (b s).u (BitCantorDenseCoefficients.add (a s).v (b s).v)
  let src := fun u : ResultInput r => u.1.1
  let env := fun u : ResultInput r => T.pair (e (src u)) (tripleTree u.1.2)
  have sum := Vector.add ctx av bv
  have first : Fast e w (fun s => resultTree tripleTree (r s)) := three_fast divide ctx au bu sum
  change Fast e w (fun s => resultTree pointTree ((r s).bind (fun z =>
    (exactDivide (a s).u z.1.d).bind (fun p =>
      (exactDivide (b s).u z.1.d).bind (fun q =>
        (exactDivide (numerator (f s) (a s) (b s) z) z.1.d).bind fun r => .ok (composed p q r))))))
  apply Fast.result_bind (fun _ => tripleTree) (fun _ => pointTree) first
  have base : Fast env (w ∘ src) (e ∘ src) := Fast.input.left
  have m := ctx.rebase src base
  have f₁ := f₀.rebase src base
  have au₁ := au.rebase src base
  have av₁ := av.rebase src base
  have bu₁ := bu.rebase src base
  have bv₁ := bv.rebase src base
  obtain ⟨A,wA⟩ := au.cap
  obtain ⟨B,wB⟩ := bu.cap
  obtain ⟨C,wC⟩ := sum.cap
  have caps (u : ResultInput r) := three_width (wA _) (wB _) (wC _) u.2
  have d : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.1.d) :=
    ⟨⟨tripleWidth A B C,fun u => (caps u).1⟩,Fast.input.right.left.left⟩
  have s : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.1.s) :=
    ⟨⟨tripleWidth A B C,fun u => (caps u).2.1⟩,Fast.input.right.left.right.left⟩
  have t : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.1.t) :=
    ⟨⟨tripleWidth A B C,fun u => (caps u).2.2.1⟩,Fast.input.right.left.right.right⟩
  have h : Vector env (w ∘ src) (n ∘ src) (fun u => u.1.2.2) :=
    ⟨⟨tripleWidth A B C,fun u => (caps u).2.2.2⟩,Fast.input.right.right⟩
  have num := numerator_fast (a := fun u => a (src u)) (b := fun u => b (src u)) (z := fun u => u.1.2)
    m f₁ au₁ av₁ bu₁ bv₁ s t h
  exact compose_quotients divide m au₁ bu₁ num d

def composedWidth (w : ℕ) : ℕ := 2*divisionWidth (tripleWidth w w w+3*w)

theorem compose_width_bound {n w : ℕ} {f : Dense (ZMod n)} {a b out : Pair n}
    (wf : f.length≤w) (au : a.u.length≤w) (av : a.v.length≤w)
    (bu : b.u.length≤w) (bv : b.v.length≤w) (h : compose f a b=.ok out) :
    out.u.length≤composedWidth w ∧ out.v.length≤divisionWidth (composedWidth w) := by
  unfold compose at h
  obtain ⟨z,got,next⟩ := bind_ok h
  let C := tripleWidth w w w
  let W := C+3*w
  have sum : (BitCantorDenseCoefficients.add a.v b.v).length≤w :=
    (dense_add_length _ _).trans_le (max_le av bv)
  obtain ⟨zd,zs,zt,zh⟩ := three_width au bu sum got
  obtain ⟨q,yes,next⟩ := bind_ok next
  obtain ⟨r,yes',next⟩ := bind_ok next
  obtain ⟨t,yes'',last⟩ := bind_ok next
  have aa : a.u.length≤W := by dsimp [W]; omega
  have bb : b.u.length≤W := by dsimp [W]; omega
  have zz : z.1.d.length≤W := by change z.1.d.length≤C at zd; dsimp [W]; omega
  have pq := exact_divide_width aa zz yes
  have pr := exact_divide_width bb zz yes'
  have l₀ := dense_mul_length z.1.s a.u
  have l₁ := dense_mul_length (BitCantorDenseCoefficients.mul z.1.s a.u) b.v
  have r₀ := dense_mul_length z.1.t b.u
  have r₁ := dense_mul_length (BitCantorDenseCoefficients.mul z.1.t b.u) a.v
  have m₀ := dense_mul_length a.v b.v
  have m₁ := dense_mul_length z.2 (BitCantorDenseCoefficients.add (BitCantorDenseCoefficients.mul a.v b.v) f)
  have l : (numerator f a b z).length≤W := by
    change z.1.s.length≤C at zs
    change z.1.t.length≤C at zt
    change z.2.length≤C at zh
    unfold numerator W
    rw [dense_add_length,dense_add_length]
    rw [dense_add_length] at m₁
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have pt := exact_divide_width l zz yes''
  rw [← Result.ok.inj last]
  let u := trim (BitCantorDenseCoefficients.mul q r)
  have pu : u.length≤composedWidth w := (trim_length _).trans ((dense_mul_length _ _).trans (by
    change q.length+r.length≤2*divisionWidth W
    omega))
  have pw : t.length≤composedWidth w := pt.trans (by change divisionWidth W≤2*divisionWidth W; omega)
  exact ⟨pu,(trim_length _).trans (division_width pw pu).2⟩

end BitYPre
