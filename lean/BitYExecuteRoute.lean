module

public import BitYPacketCursor

@[expose] public section

/-! Cost of the exact option and outcome eliminators after the two
ordered seeds. Only a successful row invokes the charged procedure. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000

noncomputable def core (compute : T) :=
  (((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index
    2)).lam.lam.lam.app (index 0)).app ((((index 2).lam.lam.lam.app T.nil.literal.lam).app (index
    1)).app T.nil.literal).lam).app ((((index 2).lam.lam.lam.app ((((((T.outer.fst.app
    T.arg.fst).app T.arg.snd).lam.lam.app (((index 2).app (index 1)).app (index 0)).lam.lam).app
    (index 1)).lam.lam.app (index 1)).app ((((((selectTag (index 3).fst [index 2, ((index 2).app
    (index 0)).lam.app (index 3).snd.fst, ((((index 2).app (index 1)).app T.nil.literal).lam.lam.app
    (index 3).snd.fst).app (index 3).snd.snd.fst]).lam.lam.lam.lam.app (index 1)).app ((((index
    2).lam.lam.lam.app ((T.arg.mk T.nil.literal).lam.app ((pairCode.app (index 8)).app (index
    2))).lam).app (index 2)).app T.nil.literal).lam).app ((((index 2).lam.lam.lam.app ((((index
    0).app (index 2)).app (index 3)).app T.nil.literal).lam).app (index 3)).app
    T.nil.literal).lam.lam).app ((((index 2).lam.lam.lam.app ((T.arg.mk T.nil.literal).lam.app
    ((pairCode.app ((index 9).app ((T.outer.fst.lam.lam.app (index 3)).app T.nil.literal))).app
    (index 4))).lam).app (index 4)).app T.nil.literal).lam.lam.lam).app T.nil.literal).lam.lam)).app
    (index 2)).app T.nil.literal).lam.lam).app T.nil.literal).lam.lam.lam.app (index 3)).app (index
    2)).app compute).app ((((index 3).app (index 2)).app (index 1)).app T.nil.literal).lam.lam.lam)
noncomputable def expr (compute hook : T) :=
  (((((((((curry 8 (core compute)).app (index 2)).app (index 1)).app (index 0)).app
    T.nil.literal).app T.nil.literal).app (T.arg.mk T.nil.literal).lam).app
    (index 7)).app (curry 3 hook))
def cap (hook r t ρ : T) := put [r,t,.nil] (curry 3 hook) ρ
noncomputable def outer (compute hook ρ : T) :=
  put [BitYSetup.get ρ 2,BitYSetup.get ρ 1,BitYSetup.get ρ 0,.nil,.nil,
    .pair (.mk .arg (.literal .nil)) ρ,BitYSetup.get ρ 7,.pair (curry 2 hook) ρ]
      (curry 8 (core compute)) ρ

def Visits (p ρ : T) (k : ℕ) := ∃ y, Within p ρ y k

theorem control {compute hook ρ : T} {i k : ℕ}
    (r : Reads compute (outer compute hook ρ) i)
    (pay : ∀ z t, Within compute (outer compute hook ρ)
        (somePair (.pair (.tag 1) z) (.bits t)) i →
      Visits hook (cap hook z.left (.bits t) ρ) k) :
    Visits (expr compute hook) ρ (i+k+1500) := by
  obtain ⟨v,h,rfl|⟨y,w,rfl,tags⟩⟩ := r
  · have u := within_eval% (expr compute hook) at ρ using [h]
    exact ⟨_,u.mono (by omega)⟩
  cases y with
  | nil =>
    have u := within_eval% (expr compute hook) at ρ using [h]
    exact ⟨_,u.mono (by omega)⟩
  | pair d z =>
    change d = .tag 0 ∨ d = .tag 1 ∨ d = .tag 2 at tags
    rcases tags with rfl|rfl|rfl
    · have u := within_eval% (expr compute hook) at ρ using [h]
      exact ⟨_,u.mono (by omega)⟩
    · obtain ⟨_,p⟩ := pay z w h
      have u := within_eval% (expr compute hook) at ρ using [h,p]
      exact ⟨_,u.mono (by omega)⟩
    · have u := within_eval% (expr compute hook) at ρ using [h]
      exact ⟨_,u.mono (by omega)⟩

end
end BitYExecute
#print axioms BitYExecute.control
