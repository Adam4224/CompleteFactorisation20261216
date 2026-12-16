module

public import BitGenusCMLayer

@[expose] public section

/-! Three distinct isolated intersections would exceed the dimension of square-level theta sections. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Filtered
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}

variable {U S : Set D.Carrier} {a b d e k m n t : ℕ} {J : Type} [Fintype J]
  {A B C F L : (I → K) → K}


variable {T : Set D.Carrier}
theorem three {Y : Fin 3 → D.Carrier} (inj : Function.Injective Y) (h : ∀ i, Y i ∈ T)
    (m : ℕ) : Count D T (3+m) 3 := by
  obtain ⟨P,p,u,v⟩ := Model.separators inj
  choose Q q z _ using fun i => Model.separate (Y i) (Y i)
  refine ⟨Fin 3,inferInstance,fun i X => P i X * Q i X ^ m,Fintype.card_fin _,
    fun i => ?_,fun c g j => ?_⟩
  · simpa only [Fintype.card_fin,one_mul] using (p i).mul ((q i).pow m)
  have e := g _ (h j)
  dsimp only at e
  rw [Finset.sum_eq_single j (fun i _ ne => by rw [v i j ne,zero_mul,mul_zero])
    (by simp),u,z,one_pow,one_mul,mul_one] at e
  exact e

theorem inner (l : Layer D S T 4 2 12) {Y : Fin 3 → D.Carrier}
    (inj : Function.Injective Y) (h : ∀ i, Y i ∈ T) (n : ℕ) :
    ∃ m, 9*n ≤ m ∧ Count D S (27+n) m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m,t,w⟩ : ∃ m, 9*n ≤ m+36 ∧ Count D S (23+n) m := by
      by_cases e : n < 4
      · exact ⟨0,by omega,empty _ _ _⟩
      obtain ⟨m,t,u⟩ := ih (n-4) (by omega)
      exact ⟨m,by omega,by rwa [show 23+n = 27+(n-4) by omega]⟩
    exact ⟨_,t,by
      rw [show 27+n = 4+(23+n) by omega]
      exact l.step w (three inj h n) (by omega)⟩

theorem outer (l : Layer D S T 4 2 12) (o : Layer D U S 1 1 4)
    {Y : Fin 3 → D.Carrier} (inj : Function.Injective Y) (h : ∀ i, Y i ∈ T) (n : ℕ) :
    ∃ m, 18*n^2 ≤ m + 18*n ∧ Count D U (30+n) m := by
  induction n with
  | zero => exact ⟨0,by simp,empty _ _ _⟩
  | succ n ih =>
    obtain ⟨m,g,t⟩ := ih
    obtain ⟨b,i,v⟩ := inner l inj h n
    rw [show 30+(n+1) = 1+(30+n) by omega]
    exact ⟨m+4*b,by nlinarith,o.step t v (by omega)⟩

theorem obstruction (limit : ∀ m, Model.Rank W 1024 m → m ≤ 64^4)
    (l : Layer D S T 4 2 12) (o : Layer D U S 1 1 4)
    {Y : Fin 3 → D.Carrier} (inj : Function.Injective Y) (h : ∀ i, Y i ∈ T) : False := by
  obtain ⟨m,g,t⟩ := outer l o inj h 994
  have u := limit m t.lattice
  norm_num at g u
  omega
end Filtered

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Filtered.obstruction
