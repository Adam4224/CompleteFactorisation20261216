module

public import BitYPacketRoute
public import BitYDelayCost

@[expose] public section

/-! Constant-cost packing and propagation in both reached combination
sites. The additional list cells are built without copying their tails. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

noncomputable def joinAux :=
  (((((((((((selectTag (index 3).fst [index 2, ((index 2).app (index 0)).lam.app (index
    3).snd.fst, ((((index 2).app (index 1)).app T.nil.literal).lam.lam.app (index 3).snd.fst).app
    (index 3).snd.snd.fst]).lam.lam.lam.lam.app (index 3)).app ((index 2).app
    YPrograms.code.Unit.unit)).app ((index 1).app (index 0)).lam).app (((index 3).app (index
    1)).app T.nil.literal).lam.lam).lam.lam.lam.lam.app (index 0)).app ((T.tag 0).literal.mk
    T.nil.literal).lam).app ((T.tag 2).literal.mk ((index 1).mk (T.nil.literal.mk
    T.nil.literal))).lam.lam).app ((T.tag 1).literal.mk (((pairCode.app (index 2)).app (index
    0)).mk T.nil.literal)).lam).lam.lam.app (index 3)).app (index 1))

theorem joinAux_cost (ρ : T) : Combines joinAux ρ 1500 := by
  intro t x tag
  cases x with
  | nil =>
    have h := within_eval% joinAux at (lastFrame joinAux T.nil (.bits t) ρ) using []
    exact ⟨_,h.mono (by decide),.inl rfl⟩
  | pair d z =>
    change d = .tag 0 ∨ d = .tag 1 ∨ d = .tag 2 at tag
    rcases tag with rfl|rfl|rfl
    · have h := within_eval% joinAux at (lastFrame joinAux (.pair (.tag 0) z) (.bits t) ρ) using []
      exact ⟨_,h.mono (by decide),.inl rfl⟩
    · have h := within_eval% joinAux at (lastFrame joinAux (.pair (.tag 1) z) (.bits t) ρ) using []
      exact ⟨_,h.mono (by decide),.inr (.inl rfl)⟩
    · have h := within_eval% joinAux at (lastFrame joinAux (.pair (.tag 2) z) (.bits t) ρ) using []
      exact ⟨_,h.mono (by decide),.inr (.inr rfl)⟩

noncomputable def joinAll :=
  (((((YPrograms.code.RoughSetupDataCursor.combine.app (index 14)).app (index 13)).app (index
    12)).app ((T.tag 1).literal.mk ((index 3).mk T.nil.literal))).app (index
    1))

theorem joinAll_cost (ρ : T) : Combines joinAll ρ 1500 := by
  intro t x tag
  cases x with
  | nil =>
    have h := within_eval% joinAll at (lastFrame joinAll T.nil (.bits t) ρ) using []
    exact ⟨_,h.mono (by decide),.inl rfl⟩
  | pair d z =>
    change d = .tag 0 ∨ d = .tag 1 ∨ d = .tag 2 at tag
    rcases tag with rfl|rfl|rfl
    · have h := within_eval% joinAll at (lastFrame joinAll (.pair (.tag 0) z) (.bits t) ρ) using []
      exact ⟨_,h.mono (by decide),.inl rfl⟩
    · have h := within_eval% joinAll at (lastFrame joinAll (.pair (.tag 1) z) (.bits t) ρ) using []
      exact ⟨_,h.mono (by decide),.inr (.inl rfl)⟩
    · have h := within_eval% joinAll at (lastFrame joinAll (.pair (.tag 2) z) (.bits t) ρ) using []
      exact ⟨_,h.mono (by decide),.inr (.inr rfl)⟩
end
end BitYReaders
#print axioms BitYReaders.joinAux_cost
#print axioms BitYReaders.joinAll_cost
