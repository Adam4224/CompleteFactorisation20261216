module

public import BitYPacketShell

@[expose] public section

/-! Cost of forwarding the real private capture and returning the
first public answer, including failures before and after pivot reads. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

noncomputable def use (finish : T) :=
  (((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index
    2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app
    ((((((T.outer.fst.app T.arg.fst).app T.arg.snd).lam.lam.app (((index 2).app (index 1)).app
    (index 0)).lam.lam).app (index 1)).lam.lam.app (index 0)).app (((index 3).app (index 1)).app
    (index 0)).lam.lam).lam).lam.lam.lam.app ((index 2).app (index 0))).app ((pairCode.app
    T.nil.literal).app T.nil.literal).lam).app (((index 3).app (index 1)).app (index
    0)).lam.lam).lam.lam.lam.app finish).app ((pairCode.app (index 1)).app (index
    0)).lam.lam)
noncomputable def route (capture finish : T) :=
  (((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index
    2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app ((index 1).app
    (index 0)).lam).lam.lam.lam.app (T.arg.fst.lam.app (index 0))).app ((pairCode.app
    T.nil.literal).app (T.arg.snd.lam.app (index 1))).lam).app (((index 2).app (index 0)).app
    (T.arg.snd.lam.app (index 1))).lam).lam.lam.app (use finish).lam).app
    capture)

variable {p q x y w t f ρ : T} {i j k : ℕ}

theorem empty (h : Within p ρ (.pair .nil w) i) :
    Within (route p q) ρ (.pair .nil w) (i+1500) := by
  have r := within_eval% (route p q) at ρ using [h]
  exact r.mono (by omega)

theorem go (a : Call f w y k) {γ : T} {r s : ℕ}
    (b : Within (index 2) γ f r) (c : Within (index 0) γ w s) :
    Within (.app (index 2) (index 0)) γ y (r+s+k+1) := a.run b c

theorem short (h : Within p ρ (.pair (.pair x .nil) w) i)
    (b : Within q (push x (use q) ρ) f j) (c : Call f w .nil k) :
    Within (route p q) ρ (.pair .nil .nil) (i+j+k+1500) := by
  have r := within_eval% (route p q) at ρ using [h,b,go c]
  exact r.mono (by omega)

theorem answer (h : Within p ρ (.pair (.pair x .nil) w) i)
    (b : Within q (push x (use q) ρ) f j) (c : Call f w (.pair (.pair y t) .nil) k) :
    Within (route p q) ρ (.pair y t) (i+j+k+1500) := by
  have r := within_eval% (route p q) at ρ using [h,b,go c]
  exact r.mono (by omega)

end
end BitYResume
#print axioms BitYResume.answer
