module

public import BitYRetainVector

@[expose] public section

/-! Unroll two Hermite sweeps over a fixed list of vector programs.
The number of generators in the chronological product is eight. -/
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

namespace Vec
variable {a t : S → ℕ} {r k : S → ℤ}

def rows (xs : List (∀ s, Zsqrtd (d s))) (s : S) :=
  xs.map (fun f => f s)

theorem sweep (xs : List (∀ s, Zsqrtd (d s)))
    (h : ∀ f ∈ xs, Vec e w f) (i : Bool) :
    Vec e w (fun s => gcdVector (coord i) (rows xs s)) := by
  induction xs with
  | nil => exact Vec.zero
  | cons x xs ih =>
    exact (h x (by simp)).joined (ih (fun f hf => h f (by simp [hf]))) i

theorem hermite (xs : List (∀ s, Zsqrtd (d s))) (h : ∀ f ∈ xs, Vec e w f) :
    Vec e w (fun s => horizontal (rows xs s)) ∧
    Vec e w (fun s => adjust (rows xs s)) := by
  let v (s : S) := vertical (rows xs s)
  have p : Vec e w v := sweep xs h true
  let ys := xs.map (fun f => fun s => subtract (v s) (f s))
  have hy : ∀ f ∈ ys, Vec e w f := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact p.shift (h g hg)
  have u : Vec e w (fun s => horizontal (rows xs s)) := by
    have same : (fun s => horizontal (rows xs s)) =
        (fun s => gcdVector (coord false) (rows ys s)) := by
      funext s
      simp only [horizontal,rows,ys,List.map_map,Function.comp_def]
      rfl
    rw [same]
    exact sweep ys hy false
  exact ⟨u,p.sub (u.smul (quotient p.re u.re))⟩

theorem natural (ha : Num e w a) :
    Vec e w (fun s => (a s : Zsqrtd (d s))) := by
  apply of_coords
  · simpa using BitYMetadata.cast ha
  · simpa using (Signed.const (e:=e) (w:=w) 0)

theorem shifted (hr : Signed e w r) :
    Vec e w (fun s => QuadraticIdeals.shift (d s) (r s)) :=
  of_coords hr (.const 1)

theorem built (hd : Signed e w d) (ha : Num e w a) (ht : Num e w t)
    (hr : Signed e w r) (hk : Signed e w k) :
    let z := fun s => product (d s) (a s) (t s) (r s) (k s)
    Vec e w (fun s => horizontal (z s)) ∧
    Vec e w (fun s => adjust (z s)) := by
  intro z
  let i (s : S) := (a s : Zsqrtd (d s))
  let j (s : S) := (t s : Zsqrtd (d s))
  let p (s : S) := QuadraticIdeals.shift (d s) (r s)
  let q (s : S) := QuadraticIdeals.shift (d s) (k s)
  let xs : List (∀ s, Zsqrtd (d s)) :=
    [fun s => i s*(j s*j s), fun s => i s*(j s*q s),
     fun s => i s*(q s*j s), fun s => i s*(q s*q s),
     fun s => p s*(j s*j s), fun s => p s*(j s*q s),
     fun s => p s*(q s*j s), fun s => p s*(q s*q s)]
  have b : Vec e w i := natural ha
  have c : Vec e w j := natural ht
  have l : Vec e w p := shifted hr
  have u : Vec e w q := shifted hk
  have hx : ∀ f ∈ xs, Vec e w f := by
    intro f hf
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact b.mul (c.mul c hd) hd
    · exact b.mul (c.mul u hd) hd
    · exact b.mul (u.mul c hd) hd
    · exact b.mul (u.mul u hd) hd
    · exact l.mul (c.mul c hd) hd
    · exact l.mul (c.mul u hd) hd
    · exact l.mul (u.mul c hd) hd
    · exact l.mul (u.mul u hd) hd
  exact hermite xs hx

end Vec
end BitYGauss
#print axioms BitYGauss.Vec.built
