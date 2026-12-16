module

public import BitYLastTicket
public import BitYPreCutoff

@[expose] public section

/-! The last argument list. Equality transport of the log costs
only a fixed number of visits. The cutoff is recomputed here. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYSetup (get)
open BitYPublic.Plan (rawCost raw_run)
open BitPrivateInitializedSlot (raw)

noncomputable def numerical := curry 4 (T.arg.lam.app T.arg)

noncomputable def result :=
  (T.arg.fst.lam.app ((((((((((YPrograms.code.BitPublicFinalClock.finish.app (index 22)).app
    ((YPrograms.code.BitPrivateInitializedSlot.raw.app (index 23)).app (index 22))).app
    (sizeCode.app (index 22))).app T.nil.literal).app (num 0).literal).app (((((numerical.app (index
    23)).app (index 22)).app T.nil.literal).app (index 4)).mk ((index 1).mk T.nil.literal))).app
    (index 2)).app (index 11)).app (index 6)).app (index 0)))

noncomputable def finishBody :=
  YPrograms.code.BitPublicFinalClock.finish.right.right.right.right.right.right.right.right.right.right

theorem installed : YPrograms.code.BitPublicFinalClock.finish = curry 10 finishBody := rfl

noncomputable def input (k N : ℕ) (ρ : T) :=
  put [num N,num (raw k N),num N.size,.nil,num 0,
    .pair (get ρ 4) (.pair (get ρ 1) .nil),get ρ 2,get ρ 11,get ρ 6,get ρ 0]
    YPrograms.code.BitPublicFinalClock.finish ρ

def fee (k N : ℕ) := rawCost k N + 38*N.size + 500

theorem execute {k N B : ℕ} {ρ y : T} (hk : get ρ 23=num k) (hn : get ρ 22=num N)
    (h : Within finishBody (input k N ρ) y B) :
    Within result ρ y.left (B+fee k N) := by
  have a := idx 23 (num k) (env:=ρ) hk
  have b := idx 22 (num N) (env:=ρ) hn
  have x := idx 4 (get ρ 4) (env:=ρ) rfl
  have r := idx 1 (get ρ 1) (env:=ρ) rfl
  have f := idx 2 (get ρ 2) (env:=ρ) rfl
  have s := idx 11 (get ρ 11) (env:=ρ) rfl
  have t := idx 6 (get ρ 6) (env:=ρ) rfl
  have p := idx 0 (get ρ 0) (env:=ρ) rfl
  have casted : Within ((((numerical.app (index 23)).app (index 22)).app T.nil.literal).app
      (index 4)) ρ (get ρ 4) 160 :=
    (Within.app (.app (.app (.app .lam a .lam) b .lam) .literal .lam) x
      (.app .lam .arg .arg)).mono (by decide)
  have sz := BitYPre.size_apply b
  have fuel := raw_run a b
  unfold result
  rw [installed]
  exact (Within.app .lam (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
    .lam b .lam) fuel .lam) sz .lam) .literal .lam) .literal .lam)
    (casted.mk (r.mk .literal)) .lam) f .lam) s .lam) t .lam) p h) Within.arg.fst).mono
    (by unfold fee; omega)

open BitYBackend (Rate)

theorem fee_rate {X : ℕ→Type} (k : ℕ) : Rate (X:=X) 0 (fun N _=>fee k N) :=
  ((BitYPublic.Plan.raw_rate k).add ((Rate.c 38).left Rate.bits)).add (Rate.c 500)

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.execute
