module

public import BitYSetupRank

@[expose] public section

/-! Use the two actual successful reader results. A single polynomial
covers every choice of accepted ranks and every returned tape. Only
the prices of the fixed form closures and argument visits are external. -/
namespace BitYSetup.Field
open BitXCode BitYCost
set_option maxRecDepth 23000
set_option maxHeartbeats 4400000
noncomputable section

theorem packet :
    ∃ power : ℕ, ∀ {N M n Q r A D K σ : ℕ} [NeZero N]
      {xs : List (Option ℤ)} {u v m ρ : T} {a b c d e f : T} {i j k l p q : ℕ}
      {input w t : List Bool} {test : ℕ → Bool},
    BitNumericalRationalSetup.run N M (N.size^3) (N.size^2) test input = some (.row (Q,r),w) →
    RoughDyadicCoefficientCursor.run σ N.size (n+2) w = some (xs,t) →
    Within a ρ (num N) i → Within b ρ (num n) j → Within c ρ .nil k →
    Within d ρ u l → Within e ρ (headValue Q r) p → Within f ρ (Guard.tree xs) q →
    InitR n (baseForm N n) u → Call u (num Q) m A → Call m (num r) v D →
    (∀ j, Call v (num j.val) (integer (baseForm N n Q r j)) K) →
    ∃ y, Within (.app (.app (.app (.app (.app (.app (finish Guard.program) a) b) c) d) e) f) ρ y
      (i+j+k+l+p+q+(N.size+n+M.size+σ.size+A+D+K+2)^power) ∧
      OutcomeR N (Strong n) (BitNumericalFieldSetup.finish (N:=N) (baseForm N n) (.row (Q,r)) xs) y := by
  obtain ⟨power,bound⟩ := uniform
  refine ⟨power,?_⟩
  intro N M n Q r A D K σ inst xs u v m ρ a b c d e f i j k l p q input w t test
    ok tape hN hn hi hb hh hx ib left right cost
  obtain ⟨qle,rle⟩ := ranks ok
  let s : Record := ⟨N,n,M,σ,Q,r,A,D,K,qle,rle⟩
  have cap : charge N n Q r A D K (allBits N n Q r σ) ≤
      (N.size+n+M.size+σ.size+A+D+K+2)^power :=
    (Nat.le_add_right (fee s) (calls s)).trans (bound s)
  have width : ∀ a, (baseForm N n Q r a).natAbs.size ≤ allBits N n Q r σ :=
    fun a => (base_bound N n Q r a).trans (Nat.le_add_right _ _)
  obtain ⟨y,run,rel⟩ := finalize hN hn hi hb hh hx ib left right cost width tape
    (Nat.le_add_left _ _)
  exact ⟨y,run.mono (Nat.add_le_add_left cap _),rel⟩

end
end BitYSetup.Field
#print axioms BitYSetup.Field.packet
