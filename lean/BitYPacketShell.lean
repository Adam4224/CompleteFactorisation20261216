module

public import BitYFixedPacket
public import BitYPreAuto

@[expose] public section

/-! The common compiled option bind, outcome dispatch, and second
reader map in the packet, auxiliary loop and numerical cursor. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

noncomputable def unpack (p : T) := ((((((((T.outer.fst.app T.arg.fst).app T.arg.snd).lam.lam.app (((index
    2).app (index 1)).app (index 0)).lam.lam).app (index 1)).lam.lam.app (index 1)).app (((index 2).app (index
    1)).app (index 0)).lam.lam).lam.lam.app (index 0)).app p.lam.lam)
noncomputable def endPair (p : T) := ((pairCode.app p).app (index 0))
noncomputable def stage (b c : T) :=
  (((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app
    (index 2)).app ((index 0).app YPrograms.code.Unit.unit)).app ((index 2).app (index 0)).lam).lam.lam.lam.app
    (index 0)).app ((T.arg.mk T.nil.literal).lam.app ((index 2).app (index 0))).lam).app
    T.nil.literal.lam).lam.lam.app (unpack (endPair b)).lam).app c)
noncomputable def choose (b c : T) :=
  (((((((((selectTag (index 3).fst [index 2, ((index 2).app (index 0)).lam.app (index 3).snd.fst, ((((index
    2).app (index 1)).app T.nil.literal).lam.lam.app (index 3).snd.fst).app (index 3).snd.snd.fst]).lam.lam.lam.lam.app
    (index 3)).app ((index 2).app YPrograms.code.Unit.unit)).app ((index 1).app (index 0)).lam).app (((index
    3).app (index 1)).app T.nil.literal).lam.lam).lam.lam.lam.lam.app (index 1)).app ((T.arg.mk
    T.nil.literal).lam.app ((pairCode.app ((T.tag 0).literal.mk T.nil.literal)).app (index 1))).lam).app
    ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((T.tag 2).literal.mk ((index 1).mk (T.nil.literal.mk
    T.nil.literal)))).app (index 2))).lam.lam).app (stage b c).lam)
noncomputable def shell (a b c : T) := ((((((((((((optionRecCode.app (index 1)).app ((index 1).app (index
    0)).lam).app (index 2)).lam.lam.lam.app (index 3)).app ((index 1).app (index 2))).app (((index 1).app (index
    0)).app (index 3)).lam).lam.lam.lam.lam.app (index 1)).app (index 0)).app T.nil.literal.lam).app ((index
    0).app (index 1)).lam.lam).lam.lam.app a).app (unpack (choose b c)).lam)

def somePair (y t : T) := T.pair (.pair y t) .nil
noncomputable def frame (b c h t ρ : T) :=
  let d := choose b c
  push h.right.left (stage b c) (push t d (push h (.lam d) (push (.pair h t) (unpack d)
    ρ)))
noncomputable def lastFrame (b y t ρ : T) :=
  let d := endPair b
  push t d (push y (.lam d) (push (.pair y t) (unpack d) ρ))

variable {a b c ρ z w x t y : T} {i j k : ℕ}
theorem empty (h : Within a ρ .nil i) :
    Within (shell a b c) ρ .nil (i+1500) := by
  have r := within_eval% (shell a b c) at ρ using [h]
  exact r.mono (by omega)

theorem halt (h : Within a ρ (somePair (.pair (.tag 0) z) w) i) :
    Within (shell a b c) ρ (somePair failed w) (i+1500) := by
  have r := within_eval% (shell a b c) at ρ using [h]
  exact r.mono (by omega)

theorem haltNil (h : Within a ρ (somePair .nil w) i) :
    Within (shell a b c) ρ (somePair failed w) (i+1500) := by
  have r := within_eval% (shell a b c) at ρ using [h]
  exact r.mono (by omega)

theorem found (h : Within a ρ (somePair (.pair (.tag 2) z) w) i) :
    Within (shell a b c) ρ (somePair (.pair (.tag 2) (.pair z.left (.pair .nil .nil)))
    w)
      (i+1500) := by
  have r := within_eval% (shell a b c) at ρ using [h]
  exact r.mono (by omega)

theorem short (h : Within a ρ (somePair (.pair (.tag 1) z) w) i)
    (u : Within c (frame b c (.pair (.tag 1) z) w ρ) .nil j) :
    Within (shell a b c) ρ .nil (i+j+1500) := by
  have r := within_eval% (shell a b c) at ρ using [h,u]
  exact r.mono (by omega)

theorem full (h : Within a ρ (somePair (.pair (.tag 1) z) w) i)
    (u : Within c (frame b c (.pair (.tag 1) z) w ρ) (somePair x t) j)
    (v : Within b (lastFrame b x t (frame b c (.pair (.tag 1) z) w ρ)) y k) :
    Within (shell a b c) ρ (somePair y t) (i+j+k+1500) := by
  have r := within_eval% (shell a b c) at ρ using [h,u,v]
  exact r.mono (by omega)

end
end BitYReaders
#print axioms BitYReaders.full
