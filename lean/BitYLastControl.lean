module

public import BitYResumeControl

@[expose] public section

/-! The control flow from a returned private log through slot validation
to the public pivot and reconstruction. Code arguments denote the four
nonconstant calls. No rejected branch invokes a later phase. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

noncomputable def endStep (result : T) :=
  (((((((((selectTag (index 3).fst [index 2, ((index 2).app (index 0)).lam.app (index 3).snd.fst,
    ((((index 2).app (index 1)).app T.nil.literal).lam.lam.app (index 3).snd.fst).app (index
    3).snd.snd.fst]).lam.lam.lam.lam.app (index 3)).app ((index 2).app YPrograms.code.Unit.unit)).app
    ((((((T.outer.fst.app T.arg.fst).app T.arg.snd).lam.lam.app (((index 2).app (index 1)).app
    (index 0)).lam.lam).app (index 1)).lam.lam.app (index 0)).app ((((((T.outer.fst.app
    T.arg.fst).app T.arg.snd).lam.lam.app (((index 2).app (index 1)).app (index 0)).lam.lam).app
    (index 1)).lam.lam.app (index 0)).app ((((index 5).app (index 3)).app (index 1)).app (index
    0)).lam.lam).lam.lam).lam).app (((index 3).app (index 1)).app T.nil.literal).lam.lam).lam.lam.lam.lam.app
    (index 0)).app T.nil.literal.lam).app ((T.arg.mk T.nil.literal).lam.app
    ((T.outer.fst.lam.lam.app (index 1)).app T.nil.literal)).lam.lam).app
    result.lam.lam.lam)

noncomputable def mapStep :=
  (((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index
    2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app
    ((((((T.outer.fst.app T.arg.fst).app T.arg.snd).lam.lam.app (((index 2).app (index 1)).app
    (index 0)).lam.lam).app (index 1)).lam.lam.app (index 0)).app (((index 3).app (index 1)).app
    (index 0)).lam.lam).lam).lam.lam.lam.app ((index 2).app (index 0))).app T.nil.literal.lam).app
    (((index 3).app (index 1)).app (index 0)).lam.lam).lam.lam.lam.app (index 1)).app (((T.arg.mk
    T.nil.literal).lam.app ((pairCode.app (index 1)).app (index 0))).lam.lam.app ((index 1).app
    (index 0))).lam).lam.lam
noncomputable def applyTo (pilot result : T) :=
  (mapStep.app pilot).app (endStep result).lam

noncomputable def branch (read pilot result : T) :=
  (((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index
    2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app ((index 1).app
    (index 0)).lam).lam.lam.lam.app read).app (((T.arg.mk T.nil.literal).lam.app ((pairCode.app
    (index 1)).app (index 0))).lam.lam.app T.nil.literal).lam).app (applyTo pilot
    result).lam)
noncomputable def returned (read pilot result : T) :=
  (((((((((((selectTag (index 4).fst [index 3, ((index 3).app (index 0)).lam.app (index
    4).snd.fst, index 1, ((index 1).app (index 0)).lam.app (index 4).snd.fst]).lam.lam.lam.lam.lam.app
    (index 4)).app ((index 0).app YPrograms.code.Unit.unit)).app ((index 3).app (index 0)).lam).app
    ((index 1).app YPrograms.code.Unit.unit)).app ((index 4).app (index 0)).lam).lam.lam.lam.lam.lam.app
    (index 1)).app (((T.arg.mk T.nil.literal).lam.app ((pairCode.app (index 1)).app (index
    0))).lam.lam.app ((T.arg.mk T.nil.literal).lam.app (index 0))).lam).app (((T.arg.mk
    T.nil.literal).lam.app ((pairCode.app (index 1)).app (index 0))).lam.lam.app
    T.nil.literal).lam).app (((T.arg.mk T.nil.literal).lam.app ((pairCode.app (index 1)).app (index
    0))).lam.lam.app T.nil.literal).lam).app (branch read pilot result).lam)
noncomputable def whole (verify read pilot result : T) :=
  (((((((((selectTag (index 3).fst [((((index 4).app (index 1)).app (index 0)).lam.lam.app (index
    3).snd.fst).app (index 3).snd.snd.fst, ((index 2).app (index 0)).lam.app (index 3).snd.fst,
    ((((((((index 4).app (index 3)).app (index 2)).app (index 1)).app (index 0)).lam.lam.lam.lam.app
    (index 3).snd.fst).app (index 3).snd.snd.fst).app (index 3).snd.snd.snd.fst).app (index
    3).snd.snd.snd.snd.fst]).lam.lam.lam.lam.app (index 3)).app (((index 4).app (index 1)).app
    (index 0)).lam.lam).app ((index 2).app (index 0)).lam).app (((((index 4).app (index 3)).app
    (index 2)).app (index 1)).app (index 0)).lam.lam.lam.lam).lam.lam.lam.lam.app (index 0)).app
    (((T.arg.mk T.nil.literal).lam.app ((pairCode.app (index 1)).app (index 0))).lam.lam.app
    verify).lam.lam).app (((T.arg.mk T.nil.literal).lam.app ((pairCode.app (index 1)).app (index
    0))).lam.lam.app T.nil.literal).lam).app (returned read pilot result).lam.lam.lam.lam)

def WithinCall (p ρ w y : T) (B : ℕ) :=
  ∃ f i j, Within p ρ f i ∧ Call f w y j ∧ i+j ≤ B

variable {p q r v x y z ρ u f w t : T} {i j k l : ℕ}

theorem WithinCall.mono (a : WithinCall p ρ w y i) (le : i≤j) : WithinCall p ρ w y j := by
  obtain ⟨f,m,n,b,c,h⟩ := a
  exact ⟨f,m,n,b,c,h.trans le⟩

noncomputable def loop := mapStep.right.right.right.left.right.left
noncomputable def bind := mapStep.right.right.right.right.right
noncomputable def mapEnv (f r w ρ : T) :=
  let γ := put [f,.pair (endStep r) ρ] mapStep ρ
  put [f,.pair bind γ,w] loop γ

theorem via (a : Within p ρ f i)
    (h : Within loop.right.right.right (mapEnv f r w ρ) y j) :
    WithinCall (applyTo p r) ρ w y (i+j+30) := by
  let γ := put [f,.pair (endStep r) ρ] mapStep ρ
  have b := idx 1 f (env:=γ) rfl
  exact ⟨_,_,_,Within.app (.app .lam a .lam) .lam
    (.app (.app .lam b .lam) .lam .lam),Call.body h,by omega⟩

theorem noRead (a : Within p ρ f i) (c : Call f w .nil j) :
    WithinCall (applyTo p r) ρ w .nil (i+j+1200) := by
  have h := within_eval% loop.right.right.right at (mapEnv f r w ρ) using [BitYResume.go c]
  exact (via a h).mono (by omega)

theorem failedRead (a : Within p ρ f i)
    (c : Call f w (.pair (.pair (.pair (.tag 0) u) t) .nil) j) :
    WithinCall (applyTo p r) ρ w (.pair (.pair .nil t) .nil) (i+j+1200) := by
  have h := within_eval% loop.right.right.right at (mapEnv f r w ρ) using [BitYResume.go c]
  exact (via a h).mono (by omega)

theorem factorRead (a : Within p ρ f i)
    (c : Call f w (.pair (.pair (.pair (.tag 2) u) t) .nil) j) :
    WithinCall (applyTo p r) ρ w (.pair (.pair (.pair u.left .nil) t) .nil) (i+j+1200) := by
  have h := within_eval% loop.right.right.right at (mapEnv f r w ρ) using [BitYResume.go c]
  exact (via a h).mono (by omega)

noncomputable def resultEnv (resultSlot x y z ρ : T) :=
  put [x,y,z] (curry 3 resultSlot) ρ

theorem rowRead (a : Within p ρ f i)
    (c : Call f w (.pair (.pair (.pair (.tag 1) (.pair (.pair x (.pair y z)) u)) t) .nil) j)
    (b : Within r (resultEnv r x y z
      (push (.pair (.tag 1) (.pair (.pair x (.pair y z)) u)) (endStep r) ρ)) v k) :
    WithinCall (applyTo p r) ρ w (.pair (.pair v t) .nil) (i+j+k+1200) := by
  have h := within_eval% loop.right.right.right at (mapEnv f r w ρ) using [BitYResume.go c,b]
  exact (via a h).mono (by omega)

end
end BitYLast
#print axioms BitYLast.rowRead
