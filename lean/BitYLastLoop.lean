module

public import BitYLastPrivate

@[expose] public section

/-! The remaining price concerns the installed class sampler,
screen limits and the private loop body on the exact tape.
The surrounding argument and return costs are paid here. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Private
open BitYResume (Request capture)
open BitPrivateInitializedSlot (raw)
open BitYPublic.Plan (rawCost raw_run)
open BitYBackend (Rate)
open BitYSetup (metadata)
variable {k N i j l : ℕ} (q : Request k N) {x y z : T}

noncomputable def body := YPrograms.code.BitPrivateCapture.run.right.right.right.right.right.right.right

theorem emitted : YPrograms.code.BitPrivateCapture.run = curry 7 body := rfl

noncomputable def before (x y : T) :=
  put [num N,.nil,x,.pair screen (opened q x y),y,num (raw k N)]
    YPrograms.code.BitPrivateCapture.run (loopEnv q x y)

noncomputable def atTape (x y : T) := push (.bits q.bits) body (before q x y)

def Price (B : ℕ) :=
  ∃ x y z i j l, Within draw (loaded q) x i ∧ Within caps (configured q x) y j ∧
    Within body (atTape q x y) z l ∧ i+j+l≤B

theorem invocation (h : Within body (atTape q x y) z l) :
    WithinCall run (loopEnv q x y) (.bits q.bits) z (l+100) := by
  let e := loopEnv q x y
  have a := idx 12 (num N) (env:=e) rfl
  have b := idx 2 x (env:=e) rfl
  have c := idx 0 (.pair screen (opened q x y)) (env:=e) rfl
  have d := idx 1 y (env:=e) rfl
  have p := idx 3 (num (raw k N)) (env:=e) rfl
  have u : Within run e (.pair body (before q x y)) 100 := by
    unfold run
    rw [emitted]
    exact (Within.app (.app (.app (.app (.app (.app .lam a .lam) .literal .lam)
      b .lam) c .lam) d .lam) p .lam).mono (by decide)
  exact ⟨_,_,_,u,Call.body h,by omega⟩

theorem paid {B : ℕ} (h : Price q B) :
    ∃ z, Within capture q.entry z (B+100+rawCost k N+500) := by
  obtain ⟨x,y,z,i,j,l,a,b,c,le⟩ := h
  exact enter q ⟨x,y,z,i,j,_,a,b,invocation q c,by omega⟩

end Private
end
end BitYLast
#print axioms BitYLast.Private.paid
