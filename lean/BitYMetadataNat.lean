module

public import BitYMetadataRoots

@[expose] public section

/-! Closed polynomial bounds used by the metadata arithmetic. -/
namespace BitYFeasible
open BitXCode BitYMetadata
variable {S : Type} {w f g : S → ℕ} {e : S → T}

theorem Small.root (h : Small w f) : Small w (fun s => rootFee (f s)) :=
  (h.add (.const 1)).mul ((((h.add (.const 3)).mul (((Small.const 160).mul h).add
    (.const 300))).add ((Small.const 100).mul h)).add (.const 200))

theorem Num.log (a : Num e w f) (b : Num e w g) :
    Num e w (fun s => Nat.log (f s) (g s)) := by
  refine ⟨b.width.mono (fun s => Nat.size_le_size (Nat.log_le_self _ _)),?_⟩
  obtain ⟨p,_,hp,ep⟩ := a.fast
  obtain ⟨q,_,hq,eq⟩ := b.fast
  exact ⟨.app (.app logCode p) q,_,((hp.add hq).add b.width.root).add (.const 13),
    fun s c => log_counted (ep s c) (eq s c)⟩

theorem Num.clog (a : Num e w f) (b : Num e w g) :
    Num e w (fun s => Nat.clog (f s) (g s)) := by
  refine ⟨b.width.mono (fun s => Nat.size_le_size ?_),?_⟩
  · by_cases lo : f s ≤ 1
    · simp only [Nat.clog_of_left_le_one lo,Nat.zero_le]
    by_cases hi : g s ≤ 1
    · simp only [Nat.clog_of_right_le_one hi,Nat.zero_le]
    rw [clog_eq (by omega) (by omega)]
    have := Nat.log_le_self (f s) (g s-1)
    omega
  obtain ⟨p,_,hp,ep⟩ := a.fast
  obtain ⟨q,_,hq,eq⟩ := b.fast
  exact ⟨.app (.app clogCode p) q,_,
    (((hp.add hq).add b.width.root).add ((Small.const 30).mul b.width)).add (.const 73),
    fun s c => clog_counted (ep s c) (eq s c)⟩

theorem Num.sqrt (b : Num e w g) : Num e w (fun s => (g s).sqrt) := by
  refine ⟨b.width.mono (fun s => Nat.size_le_size (Nat.sqrt_le_self _)),?_⟩
  obtain ⟨q,_,hq,eq⟩ := b.fast
  exact ⟨.app sqrtCode q,_,(hq.add b.width.root).add (.const 2),
    fun s c => sqrt_counted (eq s c)⟩

theorem Num.factorial (b : Num e w g) (small : Small w g) :
    Num e w (fun s => (g s).factorial) := by
  refine Num.recursion (x:=fun _ i => i.factorial) b small
    ((small.mul b.width).add (.const 1)) ?_ (Num.const 1) ?_
  · intro s i hi
    apply (Nat.size_le_size (Nat.factorial_le_pow i)).trans
    apply (BitYArithmetic.size_pow _ _).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul hi (Nat.size_le_size hi)) _
  · intro _ idx prev
    exact (((idx.add (.const 1)).mul prev)).eq (fun _ => (Nat.factorial_succ _).symm)

end BitYFeasible

set_option linter.hashCommand false in
#print axioms BitYFeasible.Num.factorial
