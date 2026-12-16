module

public import BitYPreFeasible

@[expose] public section

namespace BitYPre

open BitXCode BitYCost BitYFeasible
open BitCantorDenseCoefficients (Dense)

variable {S : Type} {e : S → T} {w n : S → ℕ}
variable {a b : ∀ s, Dense (ZMod (n s))} {x : ∀ s, ZMod (n s)}

theorem Vector.add (ctx : Modulus e w n) (a₀ : Vector e w n a) (b₀ : Vector e w n b) :
    Vector e w n (fun s => BitCantorDenseCoefficients.add (a s) (b s)) := by
  obtain ⟨A,wa⟩ := a₀.cap
  obtain ⟨B,wb⟩ := b₀.cap
  refine ⟨⟨max A B,fun s => (dense_add_length _ _).trans_le (max_le_max (wa s) (wb s))⟩,?_⟩
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  obtain ⟨Q,_,hq,eq⟩ := b₀.fast
  have fee := ((Small.const A).mul (denseUnitSmall ctx.num.width)).add (.const 40)
  refine ⟨.app (.app (.app denseAddCode N) P) Q,_,((hn.add hp).add hq).add fee,?_⟩
  intro s ρ
  have le := Nat.mul_le_mul_right (denseUnitCost (n s)) (wa s)
  exact (dense_add_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ) (eq s ρ)).mono (by omega)

theorem Vector.scale (ctx : Modulus e w n) (a₀ : Coeff e w n x) (b₀ : Vector e w n b) :
    Vector e w n (fun s => BitCantorDenseCoefficients.scale (x s) (b s)) := by
  obtain ⟨B,wb⟩ := b₀.cap
  refine ⟨⟨B,fun s => (scale_length _ _).trans_le (wb s)⟩,?_⟩
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  obtain ⟨Q,_,hq,eq⟩ := b₀.fast
  have fee := ((Small.const B).mul (denseUnitSmall ctx.num.width)).add (.const 40)
  refine ⟨.app (.app (.app denseScaleCode N) P) Q,_,((hn.add hp).add hq).add fee,?_⟩
  intro s ρ
  have le := Nat.mul_le_mul_right (denseUnitCost (n s)) (wb s)
  exact (dense_scale_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ) (eq s ρ)).mono (by omega)

theorem Vector.neg (ctx : Modulus e w n) (a₀ : Vector e w n a) :
    Vector e w n (fun s => BitCantorDenseCoefficients.neg (a s)) := by
  obtain ⟨A,wa⟩ := a₀.cap
  refine ⟨⟨A,fun s => (neg_length _).trans_le (wa s)⟩,?_⟩
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  have fee := ((Small.const A).mul (denseUnitSmall ctx.num.width)).add (.const 40)
  refine ⟨.app (.app denseNegCode N) P,_,(hn.add hp).add fee,?_⟩
  intro s ρ
  have le := Nat.mul_le_mul_right (denseUnitCost (n s)) (wa s)
  exact (dense_neg_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ)).mono (by omega)

theorem Vector.sub (ctx : Modulus e w n) (a₀ : Vector e w n a) (b₀ : Vector e w n b) :
    Vector e w n (fun s => BitCantorDenseCoefficients.sub (a s) (b s)) :=
  Vector.add ctx a₀ (Vector.neg ctx b₀)

theorem Vector.mul (ctx : Modulus e w n) (a₀ : Vector e w n a) (b₀ : Vector e w n b) :
    Vector e w n (fun s => BitCantorDenseCoefficients.mul (a s) (b s)) := by
  obtain ⟨A,wa⟩ := a₀.cap
  obtain ⟨B,wb⟩ := b₀.cap
  refine ⟨⟨A+B,fun s => (dense_mul_length _ _).trans (Nat.add_le_add (wa s) (wb s))⟩,?_⟩
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  obtain ⟨Q,_,hq,eq⟩ := b₀.fast
  have fee := ((Small.const A).mul (((Small.const (2*B)).mul (denseUnitSmall ctx.num.width)).add (.const 120))).add (.const 90)
  refine ⟨.app (.app (.app denseMulCode N) P) Q,_,((hn.add hp).add hq).add fee,?_⟩
  intro s ρ
  have h : (a s).length*denseMulRound (n s) (b s).length ≤ A*(2*B*denseUnitCost (n s)+120) := by
    unfold denseMulRound
    gcongr <;> first | exact wa s | exact wb s
  exact (dense_mul_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ) (eq s ρ)).mono (by omega)

theorem Vector.trim (ctx : Modulus e w n) (a₀ : Vector e w n a) :
    Vector e w n (fun s => BitCantorDenseDegree.trim (a s)) := by
  obtain ⟨A,wa⟩ := a₀.cap
  refine ⟨⟨A,fun s => (trim_length _).trans (wa s)⟩,?_⟩
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  have fee := ((Small.const A).mul (denseUnitSmall ctx.num.width)).add (.const 100)
  refine ⟨.app (.app denseTrimCode N) P,_,(hn.add hp).add fee,?_⟩
  intro s ρ
  have le := Nat.mul_le_mul_right (denseUnitCost (n s)) (wa s)
  exact (dense_trim_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ)).mono (by omega)

theorem Vector.lc (ctx : Modulus e w n) (a₀ : Vector e w n a) :
    Coeff e w n (fun s => BitCantorDenseDegree.lc (a s)) := by
  obtain ⟨A,wa⟩ := a₀.cap
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  have fee := ((Small.const A).mul (denseLeadSmall ctx.num.width A)).add (.const 120)
  refine ⟨.app (.app denseLcCode N) P,_,(hn.add hp).add fee,?_⟩
  intro s ρ
  have h : (a s).length*denseLeadRound (n s) (a s).length ≤ A*denseLeadRound (n s) A := by
    unfold denseLeadRound
    gcongr <;> exact wa s
  exact (dense_lc_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ)).mono (by omega)

theorem Vector.degree (ctx : Modulus e w n) (a₀ : Vector e w n a) :
    Num e w (fun s => BitCantorDenseDegree.degree (a s)) := by
  obtain ⟨A,wa⟩ := a₀.cap
  refine Num.of_small ((Small.const A).mono (fun s => (degree_length _).trans (wa s))) ?_
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  have fee := ((Small.const A).mul (denseLeadSmall ctx.num.width A)).add (.const 120)
  refine ⟨.app (.app denseDegreeCode N) P,_,(hn.add hp).add fee,?_⟩
  intro s ρ
  have h : (a s).length*denseLeadRound (n s) (a s).length ≤ A*denseLeadRound (n s) A := by
    unfold denseLeadRound
    gcongr <;> exact wa s
  exact (dense_degree_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ)).mono (by omega)

theorem Vector.zero_test (ctx : Modulus e w n) (a₀ : Vector e w n a) :
    Fast e w (fun s => .bit (BitCantorDenseDegree.zero (a s))) := by
  obtain ⟨A,wa⟩ := a₀.cap
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := a₀.fast
  have fee := ((Small.const A).mul (denseLeadSmall ctx.num.width A)).add (.const 120)
  refine ⟨.app (.app denseZeroCode N) P,_,(hn.add hp).add fee,?_⟩
  intro s ρ
  have h : (a s).length*denseLeadRound (n s) (a s).length ≤ A*denseLeadRound (n s) A := by
    unfold denseLeadRound
    gcongr <;> exact wa s
  exact (dense_zero_counted (by have := ctx.large s; omega) (en s ρ) (ep s ρ)).mono (by omega)

end BitYPre
