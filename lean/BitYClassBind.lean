module

public import BitYCertifiedRoots
public import BitYSetupBase
public import BitYPreAuto

@[expose] public section

/-! A compiled cursor bind calls the second cursor only on a returned
value. Both functions see the same saved tree for the intermediate tail. -/
namespace BitYClassBind
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000

noncomputable def body := ((((((((((optionRecCode.app (index 1)).app
    ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app (index 2)).app
    ((index 0).app YPrograms.code.Unit.unit)).app
    ((index 2).app (index 0)).lam).lam.lam.lam.app (T.arg.fst.lam.app (index 0))).app (((index 3).app (index 0)).app (T.arg.snd.lam.app (index 1))).lam).app ((pairCode.app T.nil.literal).app (T.arg.snd.lam.app (index 1))).lam).lam.app
    ((index 2).app (index 0)))
noncomputable def saved (f g ρ : T) := T.pair body (push g body.lam (push f body.lam.lam ρ))

variable {ρ x y f g u w r z p q : T} {i j k : ℕ}

theorem known {a b c : T} {K : ℕ} (h : Call a b c K) :
    ∀ {p q ρ : T} {i j : ℕ}, Within p ρ a i → Within q ρ b j →
      Within (p.app q) ρ c (i+j+K+1) := fun {_ _ _ _ _} d e => h.run d e

theorem start (a : Within p ρ f i) (b : Within q ρ g j) :
    Within ((body.lam.lam.lam.app p).app q) ρ (saved f g ρ) (i+j+5) :=
  (Within.app (.app .lam a .lam) b .lam).mono (by omega)

theorem stop (a : Call f x (.pair .nil w) i) (g ρ : T) :
    Call (saved f g ρ) x (.pair .nil w) (i+350) := by
  have b := @known _ _ _ _ a
  have t := within_eval% body at (T.pair x (saved f g ρ)) using [b]
  exact Call.body (t.mono (by omega))

theorem success (a : Call f x (.pair (.pair u .nil) w) i) (b : Call g u r j)
    (c : Call r w z k) (ρ : T) :
    Call (saved f g ρ) x z (i+j+k+350) := by
  have ma := @known _ _ _ _ a
  have mb := @known _ _ _ _ b
  have mc := @known _ _ _ _ c
  have t := within_eval% body at (T.pair x (saved f g ρ)) using [ma,mb,mc]
  exact Call.body (t.mono (by omega))

end
end BitYClassBind
#print axioms BitYClassBind.success
