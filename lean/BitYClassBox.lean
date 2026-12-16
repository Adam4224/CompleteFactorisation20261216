module

public import BitYClassInner
public import BitYClassProposalRate

@[expose] public section

/-! Three factored bands followed by a finite draw and thinning test.
This is the code reached from a legal label, with its exact arguments. -/
namespace BitYClassBox
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYClassInner (chain Job Made)
open BitYClassRetry (loop)
open BitYClassProposal (worker Boxes)
open BitYPrivate (drawLimitTree)
open KalaiOuterAcceptance (scale)
open KalaiBinaryClassCursor (Limits)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 6200000

noncomputable def part1 :=
  ((loop.lam.lam.app ((((((YPrograms.code.KalaiBinaryClassCursor.factored.app T.nil.literal).app
    T.nil.literal).app ((powCode.app (num 2).literal).app (index 2))).app
    (YPrograms.code.KalaiDyadicProposal.bandUpper.app (index 2))).app ((index 0).fst.lam.app (index
    0))).app ((index 0).snd.fst.lam.app (index 0)))).app ((index 0).snd.snd.fst.lam.app (index
    0)))

noncomputable def part2 :=
  ((loop.lam.lam.app ((((((YPrograms.code.KalaiBinaryClassCursor.factored.app T.nil.literal).app
    T.nil.literal).app ((powCode.app (num 2).literal).app (index 2))).app
    (YPrograms.code.KalaiDyadicProposal.bandUpper.app (index 2))).app ((index 0).fst.lam.app (index
    1))).app ((index 0).snd.fst.lam.app (index 1)))).app ((index 0).snd.snd.fst.lam.app (index
    1)))

noncomputable def part3 :=
  ((loop.lam.lam.app ((((((YPrograms.code.KalaiBinaryClassCursor.factored.app T.nil.literal).app
    T.nil.literal).app (num 1).literal).app ((powCode.app (num 2).literal).app ((subCode.app
    ((subCode.app (index 5)).app ((mulCode.app (num 2).literal).app (index 4)))).app (index 3)))).app
    ((index 0).fst.lam.app (index 2))).app ((index 0).snd.fst.lam.app (index 2)))).app ((index
    0).snd.snd.fst.lam.app (index 2)))

noncomputable def part4 :=
  ((YPrograms.code.KalaiBinaryClassCursor.index.app ((powCode.app (num 2).literal).app ((addCode.app
    (index 5)).app (num 1).literal))).app ((index 0).fst.lam.app (index
    3)))

noncomputable def test :=
  (((leCode.app ((addCode.app (index 0)).app (num 1).literal)).app ((((((BitYDelayed.call
    BitYDelayed.tail).lam.lam.app (index 0)).app (((((((((BitYChoices.listCases.app (index 2)).app
    ((index 1).app YPrograms.code.Unit.unit)).app (((index 2).app (index 1)).app (index
    0)).lam.lam).lam.lam.lam.app (index 1)).app (index 4).lam.lam).app (((index 6).app (index 2)).app
    ((T.arg.app T.nil.literal).lam.app (index 0))).lam.lam.lam).app (index 0)).lam.lam.lam.lam.app
    (index 2)).app (index 1))).lam.lam.lam.app ((mulCode.app (index 1)).app (index 0)).lam.lam).app (num
    1).literal).app ((index 0).fst.lam.app (index 3)))).branch ((pairCode.app T.nil.literal).app (index
    0)).lam (((((((((YPrograms.code.KalaiCarriedFactors.runFactored.app (index 8)).app ((index
    0).fst.lam.app (index 3))).app ((index 0).fst.lam.app (index 2))).app ((index 0).fst.lam.app (index
    1))).app T.nil.literal).app T.nil.literal).app T.nil.literal).app ((index 0).fst.lam.app (index
    4))).app ((index 0).snd.snd.snd.fst.lam.app (index 4))))

noncomputable def fourth := chain part4 test
noncomputable def third := chain part3 fourth
noncomputable def second := chain part2 third
noncomputable def first := chain part1 second

theorem installed : YPrograms.code.KalaiBinaryClassCursor.rectangle = curry 7 first := rfl

variable {N i j K : ℕ} {ρ : T} {L : Limits}

noncomputable def frame (ρ : T) (N : ℕ) (L : Limits) (i j : ℕ) :=
  push (.pair (num i) (num j)) worker (BitYClassProposal.env ρ N L)

noncomputable def initial (ρ : T) (N : ℕ) (L : Limits) (i j : ℕ) :=
  put [.nil,.nil,num N,num (scale N),num i,num j,drawLimitTree L] (curry 7 first) (frame ρ N L i j)

theorem reduce (h : ∀ i j, 2*i+j ≤ scale N → Job first (initial ρ N L i j) K) :
    Boxes N L ρ (K+K+90) := by
  intro i j le
  obtain ⟨g,make,run⟩ := h i j le
  let e := frame ρ N L i j
  have n := idx 3 (num N) (env:=e) rfl
  have s := idx 1 (num (scale N)) (env:=e) rfl
  have a : Within (T.arg.fst.lam.app (index 0)) e (num i) 7 := .app .lam .arg Within.arg.left
  have b : Within (T.arg.snd.lam.app (index 0)) e (num j) 7 := .app .lam .arg Within.arg.right
  have l := idx 2 (drawLimitTree L) (env:=e) rfl
  refine ⟨g,K+90,K,Call.body ?_,run,by omega⟩
  change Within worker e g _
  unfold worker
  rw [installed]
  exact (Within.app (.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam)
    n .lam) s .lam) a .lam) b .lam) l make).mono (by omega)

end
end BitYClassBox
#print axioms BitYClassBox.reduce
