module

public import BitYLastLoop

@[expose] public section

/-! Charge the initial call on the original bit suffix. No arithmetic
on a shared class is required when the sampler gives up. -/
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


noncomputable def onDraw := body.right.left.right
noncomputable def onClass := onDraw.right.right.right

noncomputable def dispatch (r : T) :=
  (((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app
    (index 2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app
    ((index 1).app (index 0)).lam).lam.lam.lam.app (T.arg.fst.lam.app (index 0))).app
    ((pairCode.app T.nil.literal).app (T.arg.snd.lam.app (index 1))).lam).app r.lam)

theorem emitted_draw :
    body = T.app (dispatch onClass).lam ((index 4).app (index 0)) := rfl

variable {u w ρ v : T}

theorem no_class (ρ r w : T) :
    Within (dispatch r) (push (.pair .nil w) (dispatch r) ρ) (.pair .nil w) 500 := by
  have a := within_eval% (dispatch r) at (push (.pair .nil w) (dispatch r) ρ) using []
  exact a.mono (by decide)

theorem has_class {r : T}
    (h : Within r (push u r (push (.pair (.pair u .nil) w) (dispatch r) ρ)) v i) :
    Within (dispatch r) (push (.pair (.pair u .nil) w) (dispatch r) ρ) v (i+500) := by
  have a := within_eval% (dispatch r) at (push (.pair (.pair u .nil) w) (dispatch r) ρ) using [h]
  exact a.mono (by omega)

noncomputable def firstEnv (x y u w : T) :=
  push u onClass (push (.pair (.pair u .nil) w) onDraw (atTape q x y))

def First (x y : T) (B : ℕ) :=
  ∃ t w i, Call x (.bits q.bits) (.pair t w) i ∧
    ((t=.nil ∧ i≤B) ∨ ∃ u v j, t=.pair u .nil ∧
      Within onClass (firstEnv q x y u w) v j ∧ i+j≤B)

theorem first_paid {B : ℕ} (h : First q x y B) :
    ∃ v, Within body (atTape q x y) v (B+550) := by
  obtain ⟨t,w,i,call,rest⟩ := h
  have a := idx 4 x (env:=atTape q x y) rfl
  have b := idx 0 (.bits q.bits) (env:=atTape q x y) rfl
  have c := call.run a b
  rcases rest with ⟨rfl,le⟩|⟨u,v,j,rfl,paid,le⟩
  · exact ⟨_,(Within.app .lam c (no_class _ onClass w)).mono (by omega)⟩
  · have d := has_class (u:=u) (w:=w) (r:=onClass) (ρ:=atTape q x y) paid
    exact ⟨_,(Within.app .lam c d).mono (by omega)⟩

theorem initial_price {B : ℕ}
    (d : Within draw (loaded q) x i) (c : Within caps (configured q x) y j)
    (run : First q x y B) : Price q (i+j+B+550) := by
  obtain ⟨z,h⟩ := first_paid q run
  exact ⟨x,y,z,i,j,_,d,c,h,by omega⟩

end Private
end
end BitYLast
#print axioms BitYLast.Private.initial_price
