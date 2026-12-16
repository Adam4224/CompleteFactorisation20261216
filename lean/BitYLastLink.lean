module

public import BitYLastControl
public import BitYResumeForms

@[expose] public section

/-! Exact decomposition of the last fourteen arguments and the
auxiliary access closure used by the installed public continuation. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYResume (Request use)
open BitYSetup (metadata form)

noncomputable def numerical : T := YPrograms.code.BitPublicPaidTerminal.numericalRows

noncomputable def direct :=
  ((YPrograms.code.LiteralChronologicalBackend.verify.app (index 14)).app (index
    1))
noncomputable def slots :=
  ((((YPrograms.code.BitPublicFinalCursor.readSlotsWith.app (index 18)).app (index 17)).app
    T.nil.literal).app (index 3))
noncomputable def pilot :=
  (((((((((((((YPrograms.code.BitXUncut.readPublic.app (index 19)).app (index 18)).app (index
    17)).app (index 16)).app T.nil.literal).app (index 14)).app (index 13)).app T.nil.literal).app
    T.nil.literal).app (index 10)).app T.nil.literal).app (index 8)).app (index
    0))
noncomputable def result :=
  (T.arg.fst.lam.app ((((((((((YPrograms.code.BitPublicFinalClock.finish.app (index 22)).app
    ((YPrograms.code.BitPrivateInitializedSlot.raw.app (index 23)).app (index 22))).app
    (sizeCode.app (index 22))).app T.nil.literal).app (num 0).literal).app (((((numerical.app (index
    23)).app (index 22)).app T.nil.literal).app (index 4)).mk ((index 1).mk T.nil.literal))).app
    (index 2)).app (index 11)).app (index 6)).app (index 0)))

theorem mounted : YPrograms.code.BitXUncut.finish =
    curry 14 (whole direct slots pilot result) := rfl

variable {k N : ℕ} (q : Request k N)

noncomputable def origin (h v : T) := push (.pair h v) (use BitYResume.finish) q.entry
noncomputable def base (h v : T) :=
  put [num k,num N,num q.n,num q.m,.nil,q.g,q.u,.nil,.nil,.pair metadata q.payload,
    .nil,.pair BitYResume.aux (q.fieldEnv (origin q h v)),h,v]
    YPrograms.code.BitXUncut.finish (origin q h v)

theorem setup {h v w y : T} {B : ℕ}
    (a : WithinCall (whole direct slots pilot result) (base q h v) w y B) :
    WithinCall BitYResume.finish (origin q h v) w y (B+500) := by
  obtain ⟨f,i,j,b,c,le⟩ := a
  let e := origin q h v
  have r := idx 14 (num k) (env:=e) rfl
  have n := idx 13 (num N) (env:=e) rfl
  have d := idx 12 (num q.n) (env:=e) rfl
  have m := idx 11 (num q.m) (env:=e) rfl
  have g := idx 9 q.g (env:=e) rfl
  have u := idx 8 q.u (env:=e) rfl
  have t := idx 5 (.pair metadata q.payload) (env:=e) rfl
  have p := idx 3 (.pair form q.payload) (env:=e) rfl
  have x := idx 0 (.pair h v) (env:=e) rfl
  have z : Within BitYResume.finish e f (i+500) := by
    unfold BitYResume.finish
    rw [mounted, BitYResume.aux_eq]
    exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
      .lam r .lam) n .lam) d .lam) m .lam) .literal .lam) g .lam) u .lam) .literal .lam)
        .literal .lam) t .lam) .literal .lam)
        (.app (.app (.app (.app (.app (.app (.app .lam r .lam) n .lam) d .lam) m .lam)
          .literal .lam) g .lam) p .lam) .lam) (.app .lam x Within.arg.fst) .lam)
        (.app .lam x Within.arg.snd) b).mono (by omega)
  exact ⟨f,_,_,z,c,by omega⟩

end
end BitYLast
#print axioms BitYLast.setup
