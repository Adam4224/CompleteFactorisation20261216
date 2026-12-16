module

public import BitYLastCases
public import BitYLastVerify

@[expose] public section

/-! The direct factor test is reached with the original N. The
preparation cost of a successful log read includes partial application
even on the private exits which discard that closure. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000


variable {a b c p ρ x y w f : T} {i j N d : ℕ}

noncomputable def test := (checkCode.app (index 14)).app (index 1)
noncomputable def early :=
  (((T.arg.mk T.nil.literal).lam.app ((pairCode.app (index 1)).app (index 0))).lam.lam.app test)

def candidate (d : ℕ) (x : T) := T.pair (.tag 0) (.pair (num d) (.pair x .nil))

theorem found (h : BitYSetup.get (.pair (candidate d x) ρ) 12 = num N) :
    ∃ u, WithinCall (whole test a b c) (.pair (candidate d x) ρ) w
      (.pair (.pair u w) .nil) (checkPrice N d+1500) := by
  let e := put [num d,x] (curry 2 early) (.pair (candidate d x) ρ)
  obtain ⟨u,t⟩ := check (idx 14 (num N) (env:=e) h) (idx 1 (num d) (env:=e) rfl)
  have z := within_eval% (T.app (whole test a b c) (.literal w)) at (.pair (candidate d x) ρ)
    using [t]
  exact ⟨_,(splitCall z).mono (by omega)⟩

theorem prepare (h : Within a ρ (.pair x .nil) i)
    (q : Within b (push x (applyTo b c) ρ) f j) :
    ∃ g, Within (branch a b c) ρ g (i+j+1200) := by
  let e := push x (applyTo b c) ρ
  let γ := put [f,.pair (endStep c) e] mapStep e
  have l := idx 1 f (env:=γ) rfl
  have u := Within.app (.app .lam q .lam) (Within.lam (p:=endStep c))
    (.app (.app .lam l .lam) .lam .lam)
  generalize hu : (1+j+1+1+1+(1+(2*1+2)+1+1+1+1+1)+1) = m at u
  change Within (applyTo b c) e _ m at u
  have r := within_eval% (branch a b c) at ρ using [h,u]
  exact ⟨_,r.mono (by omega)⟩

end
end BitYLast
#print axioms BitYLast.found
#print axioms BitYLast.prepare
