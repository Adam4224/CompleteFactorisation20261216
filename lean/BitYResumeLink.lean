module

public import BitYResumeControl
public import BitYEntry
public import BitYSetupCalls

@[expose] public section

/-! The curried code invoked after probing. Capture is evaluated first.
The public reader is used on the exact private answer and suffix. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

open BitYSetup (get NextCalls metadata form)

noncomputable def capture :=
  (((((((((((YPrograms.code.BitPrivatePaidPublic.capture.app (index 13)).app (index 12)).app
    (index 11)).app (index 10)).app T.nil.literal).app (index 8)).app (index 4)).app
    T.nil.literal).app T.nil.literal).app T.nil.literal).app (index 0))
noncomputable def finish :=
  ((((((((((((((YPrograms.code.BitXUncut.finish.app (index 14)).app (index 13)).app (index
    12)).app (index 11)).app T.nil.literal).app (index 9)).app (index 8)).app T.nil.literal).app
    T.nil.literal).app (index 5)).app T.nil.literal).app (((((((YPrograms.code.BitDenseSeededWatchdog.auxForm.app
    (index 14)).app (index 13)).app (index 12)).app (index 11)).app T.nil.literal).app (index
    9)).app (index 3))).app (T.arg.fst.lam.app (index 0))).app (T.arg.snd.lam.app (index
    0)))
noncomputable def start :=
  ((((((((((((((YPrograms.code.BitXUncut.continued.app (index 24)).app (index 23)).app (index
    17)).app (index 16)).app T.nil.literal).app (index 7)).app (index 6)).app T.nil.literal).app
    T.nil.literal).app (index 5)).app T.nil.literal).app (index 3)).app T.nil.literal).app
    (index 0))

theorem mounted : YPrograms.code.BitXUncut.continued = curry 14 (route capture finish) := rfl

noncomputable def frame (k N n m : ℕ) (g u s w ρ : T) :=
  let a := put [u,.pair metadata s,.nil,.pair form s,.nil,.nil,w] (curry 7 start) ρ
  put [num k,num N,num n,num m,.nil,g,u,.nil,.nil,.pair metadata s,.nil,.pair form s,.nil,w]
    YPrograms.code.BitXUncut.continued a

structure Slots (k N n m : ℕ) (g ρ : T) : Prop where
  config : get ρ 17 = num k
  input : get ρ 16 = num N
  main : get ρ 10 = num n
  aux : get ρ 9 = num m
  object : get ρ 0 = g

variable {k N n m B : ℕ} {g u s w ρ y : T}

theorem nextCalls (slots : Slots k N n m g ρ)
    (h : Within (route capture finish) (frame k N n m g u s w ρ) y B) :
    NextCalls (.pair (curry 6 start) ρ) u s w y (B+500) := by
  let a := put [u,.pair metadata s,.nil,.pair form s,.nil,.nil,w] (curry 7 start) ρ
  have k₀ := idx 24 (num k) (env:=a) slots.config
  have N₀ := idx 23 (num N) (env:=a) slots.input
  have n₀ := idx 17 (num n) (env:=a) slots.main
  have m₀ := idx 16 (num m) (env:=a) slots.aux
  have d := idx 7 g (env:=a) slots.object
  have t : Within start a y (B+490) := by
    have p := idx 6 u (env:=a) rfl
    have q := idx 5 (.pair metadata s) (env:=a) rfl
    have f := idx 3 (.pair form s) (env:=a) rfl
    have t := idx 0 w (env:=a) rfl
    exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
      .lam k₀ .lam) N₀ .lam) n₀ .lam) m₀ .lam) .literal .lam) d .lam) p .lam) .literal .lam)
      .literal .lam) q .lam) .literal .lam) f .lam) .literal .lam) t h).mono (by omega)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,Call.body .lam,Call.body .lam,Call.body .lam,
    Call.body .lam,Call.body .lam,Call.body .lam,Call.body t,by omega⟩

end
end BitYResume
#print axioms BitYResume.mounted
#print axioms BitYResume.nextCalls
