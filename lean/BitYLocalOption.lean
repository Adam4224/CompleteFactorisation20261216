module

public import BitYLocalSignCode

@[expose] public section

/-! Option and packet constructors shared between prepareUnit
and the ramified lifting branch of prepare. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
noncomputable def mapCode :=
  (((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app
    (index 2)).lam.lam.lam.app (index 2)).app ((index 0).app YPrograms.code.Unit.unit)).app
    ((index 2).app (index 0)).lam).lam.lam.lam.app (index 0)).app
    ((T.arg.mk T.nil.literal).lam.app ((index 2).app (index 0))).lam).app T.nil.literal.lam).lam.lam

theorem map_none (f : T) (h : Within x ρ .nil i) :
    Within ((mapCode.app f.lam).app x) ρ .nil (i+300) := by
  have z := within_eval% ((mapCode.app f.lam).app x) at ρ using [h]
  exact z.mono (by omega)

theorem map_some (h : Within x ρ (.pair y .nil) i) (k : Within f (push y f ρ) v j) :
    Within ((mapCode.app f.lam).app x) ρ (.pair v .nil) (i+j+300) := by
  have z := within_eval% ((mapCode.app f.lam).app x) at ρ using [h,k]
  exact z.mono (by omega)

theorem pair (h : Within x ρ a i) (k : Within y ρ v j) :
    Within ((pairCode.app x).app y) ρ (.pair a v) (i+j+15) :=
  (Within.app (.app .lam h .lam) k (.mk Within.outer.left .arg)).mono (by omega)

theorem somePair (h : Within x ρ a i) :
    Within ((T.arg.mk T.nil.literal).lam.app x) ρ (.pair a .nil) (i+8) :=
  (Within.app .lam h (.mk .arg .literal)).mono (by omega)

noncomputable def noneCode := YPrograms.code.KalaiLocalRootProgram.noRoots
theorem noRoots {k' : ℕ} (h : Within x ρ a i) (k : Within y ρ v j) (l : Within z ρ s k') :
    ∃ t, Within (((noneCode.app x).app y).app z) ρ t (i+j+k'+30) ∧ Narrow q K t := by
  exact ⟨_,(Within.app (.app (.app .lam h .lam) k .lam) l (.mk (.literal (y:=num 0))
    (.mk (.lam (p:=T.arg)) (.mk (.literal (y:=.nil)) (.literal (y:=.nil)))))).mono (by omega),
    0,rfl,by decide,fun _ u => absurd u (by omega)⟩

end BitYLocal
#print axioms BitYLocal.map_some
