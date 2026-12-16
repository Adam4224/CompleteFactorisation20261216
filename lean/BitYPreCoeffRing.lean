module

public import BitYPreCoeff
public import BitYPreAddGate

@[expose] public section

namespace BitYPre

open BitXCode BitYCost BitYFeasible
open BitCantorDenseCoefficients (Dense coeff)
open scoped BigOperators

variable {S : Type} {e : S → T} {w n : S → ℕ}
variable {a b : ∀ s, ZMod (n s)}

theorem Coeff.add (ctx : Modulus e w n) (a₀ : Coeff e w n a) (b₀ : Coeff e w n b) :
    Coeff e w n (fun s => a s+b s) := by
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  obtain ⟨Q,_,hq,eq⟩ := b₀.fast
  have fee := ((Small.const 700).mul ((ctx.num.width.add (.const 1)).pow 2)).add (.const 24)
  exact ⟨.app (.app (.app zmodAddCode N) P) Q,_,((hn.add hp).add hq).add fee,
    fun s ρ => mod_add_counted (ctx.pos s) (en s ρ) (ep s ρ) (eq s ρ)⟩

theorem Coeff.mul (ctx : Modulus e w n) (a₀ : Coeff e w n a) (b₀ : Coeff e w n b) :
    Coeff e w n (fun s => a s*b s) := by
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  obtain ⟨Q,_,hq,eq⟩ := b₀.fast
  have fee := ((Small.const 700).mul ((ctx.num.width.add (.const 1)).pow 2)).add (.const 24)
  exact ⟨.app (.app (.app zmodMulCode N) P) Q,_,((hn.add hp).add hq).add fee,
    fun s ρ => mod_mul_counted (ctx.pos s) (en s ρ) (ep s ρ) (eq s ρ)⟩

theorem Coeff.neg (ctx : Modulus e w n) (a₀ : Coeff e w n a) : Coeff e w n (fun s => -a s) := by
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  have fee := ((Small.const 700).mul ((ctx.num.width.add (.const 1)).pow 2)).add (.const 19)
  exact ⟨.app (.app zmodNegCode N) P,_,(hn.add hp).add fee,
    fun s ρ => mod_neg_counted (ctx.pos s) (en s ρ) (ep s ρ)⟩

theorem Coeff.pow (ctx : Modulus e w n) (a₀ : Coeff e w n a) (k : ℕ) :
    Coeff e w n (fun s => (a s)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using Coeff.one ctx
  | succ k ih => simpa only [pow_succ] using Coeff.mul ctx ih a₀

theorem Coeff.sum (ctx : Modulus e w n) {d : ℕ} (f : Fin d → ∀ s, ZMod (n s))
    (entries : ∀ i, Coeff e w n (f i)) : Coeff e w n (fun s => ∑ i, f i s) := by
  induction d with
  | zero => simpa only [Fin.sum_univ_zero] using Coeff.zero ctx
  | succ d ih =>
    simpa only [Fin.sum_univ_succ] using Coeff.add ctx (entries 0) (ih (fun i => f i.succ) (fun i => entries i.succ))

theorem Vector.ofFn (d : ℕ) (f : Fin d → ∀ s, ZMod (n s))
    (entries : ∀ i, Coeff e w n (f i)) :
    Vector e w n (fun s => List.ofFn fun i => f i s) := by
  induction d with
  | zero => simpa only [List.ofFn_zero] using (Vector.nil : Vector e w n (fun _ => []))
  | succ d ih =>
    simpa only [List.ofFn_succ] using Vector.cons (entries 0) (ih (fun i => f i.succ) (fun i => entries i.succ))

private theorem dense_head_at {n : ℕ} (pos : 0<n) (p : Dense (ZMod n)) (i : ℕ) :
    (denseTree (p.drop i)).left = residue n (coeff p i) := by
  induction i generalizing p with
  | zero =>
    cases p with
    | nil => change T.nil = residue n 0; rw [residue_pos pos,ZMod.val_zero,num_zero]
    | cons a p => rfl
  | succ i ih =>
    cases p with
    | nil => change T.nil = residue n 0; rw [residue_pos pos,ZMod.val_zero,num_zero]
    | cons a p => exact ih p

theorem Vector.coeff_at (ctx : Modulus e w n) {p : ∀ s, Dense (ZMod (n s))}
    (a : Vector e w n p) (i : ℕ) : Coeff e w n (fun s => coeff (p s) i) := by
  obtain ⟨A,_,small,h⟩ := a.fast
  refine ⟨.fst (nthTail i A),_,(small.add (.const i)).add (.const 1),?_⟩
  intro s ρ
  dsimp only
  rw [← dense_head_at (ctx.pos s) (p s) i]
  exact (nth_tail_counted (h s ρ) i).fst

end BitYPre
