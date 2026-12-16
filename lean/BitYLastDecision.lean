module

public import BitYLastAbsolute
public import BitYLastAllowance

@[expose] public section

/-! Read the public backend result. Only a returned row uses
the absolute-index lookup, sort, and scalar continuation. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (Response RPivots)
open BitYBackend (Rate Cost Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)

variable {k N : ℕ}

open BitYPre (add_apply mul_apply)
open BitYSetup (get)
open LiteralSelectedRows (absolute)

noncomputable def runPublic :=
  (((((((YPrograms.code.BitPublicBackendClock.runRows.app (index 10)).app (index 9)).app (index 8)).app
    (index 6)).app (index 5)).app (index 4)).app (index 0))
noncomputable def rowCount :=
  ((addCode.app ((addCode.app (sizeOfListBody.lam.app ((index 0).fst.lam.app (index 6)))).app
    (sizeOfListBody.lam.app ((index 0).snd.fst.lam.app (index 6))))).app (num 1).literal)
noncomputable def firstCost :=
  ((mulCode.app ((mulCode.app (num 64).literal).app ((addCode.app (index 8)).app (num 1).literal))).app
    ((addCode.app ((addCode.app (index 0)).app (sizeOfListBody.lam.app (index 3)))).app (num 1).literal))
noncomputable def absCall :=
  ((((YPrograms.code.LiteralSelectedRows.absolute.app (index 13)).app (index 12)).app (index 9)).app (index 4))
noncomputable def decideRow (result : T) :=
  (((((((((selectTag (index 3).fst [index 2, ((index 2).app (index 0)).lam.app (index 3).snd.fst,
    ((((index 2).app (index 1)).app T.nil.literal).lam.lam.app (index 3).snd.fst).app
    (index 3).snd.snd.fst]).lam.lam.lam.lam.app (index 3)).app ((index 2).app
    YPrograms.code.Unit.unit)).app ((index 1).app (index 0)).lam).app (((index 3).app
    (index 1)).app T.nil.literal).lam.lam).lam.lam.lam.lam.app (T.arg.fst.lam.app (index 2))).app
    ((pairCode.app T.nil.literal).app ((addCode.app (index 1)).app (T.arg.snd.lam.app (index 3)))).lam).app
    ((pairCode.app ((T.arg.mk T.nil.literal).lam.app ((T.outer.fst.lam.lam.app (index 1)).app
    T.nil.literal))).app ((addCode.app (index 2)).app (T.arg.snd.lam.app (index 4)))).lam.lam).app result.lam)
noncomputable def decision := remaining.right.left.right.right.left.right.right.left.right
noncomputable def scalar := decision.right.right.right.right.left.right

theorem exposed : remaining = T.app (.lam (.app (.lam (.app
    (.lam (decideRow (.app (.lam scalar) absCall))) firstCost)) rowCount)) runPublic := rfl

variable {p ρ r u x y : T} {i j l : ℕ}

def dispatchEnv (p : T) (a b : ℕ) (ρ : T) :=
  T.pair (num a) (.pair ρ.left (.pair ρ.right.left
    (.pair ρ.right.right.left (.pair (.pair p (num b)) ρ.right.right.right))))

def tickFee (a b : ℕ) := 15*a.size+64*b.size+1500

theorem stop (u : T) (a b : ℕ) (ρ : T) :
    ∃ v, Within (decideRow r) (dispatchEnv (.pair (.tag 0) u) a b ρ) v
      (tickFee a b) := by
  let e := dispatchEnv (.pair (.tag 0) u) a b ρ
  have h := within_eval% (decideRow r) at e using [add_apply (m:=a) (n:=b)]
  exact ⟨_,h.mono (by unfold tickFee; omega)⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.exposed
