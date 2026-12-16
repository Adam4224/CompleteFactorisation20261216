module

public import BitYLastSelect
public import BitYLastCore

@[expose] public section

/-! Consume the actual ordered selector before asking for a comparison
with the reconstruction budget. Only the selected IDs reach runRows. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (Response RPivots)
open BitYBackend (Rate Cost Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)

variable {k N : ℕ}
noncomputable def remaining := finishBody.right.left.right

noncomputable def frame (s : Stage k N) (y : T) :=
  input k N (lastEnv s.r y.left.left s.ρ)

def post (s : Stage k N) (y : T) (z : Final k N) (limit : ℕ) :=
  ∀ ids, RL (RIndex z.call.archive) z.call.ids ids →
    ∃ u, Within remaining (push ids remaining (frame s y)) u limit

def subtotal (z : Final k N) :=
  selection z.call.archive.privateRows.length z.call.archive.pivotRows.length+80

theorem supply (s : Stage k N) (z : Final k N) {y : T} {L : ℕ}
    (r : Response N N.size (source s.v) y)
    (reached : ∃ t, source s.v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t))
    (ready : post s y z L)
    (from_log : let _ := s.v.nz; z.call.archive.privateRows=numericalRows k N s.v.log) :
    ∃ u, Within finishBody (frame s y) u (subtotal z+L) := by
  let _ := s.v.nz
  obtain ⟨t,eq⟩ := reached
  rw [eq] at r
  obtain ⟨_,rfl,v,w,rfl,h,_⟩ := r
  obtain ⟨f,_,out,_,p,x,rfl,hp,hx⟩ := h.2.1
  let e := lastEnv s.r v s.ρ
  have a : BitYSetup.get e 4=s.x := s.head.log
  have hlog : RRows (raw k N) z.call.archive.privateRows (BitYSetup.get e 4) := by
    rw [a,from_log]
    exact BitYFlagSolve.log_repr s.hx
  let g := input k N e
  obtain ⟨ids,c,hc⟩ := select_body (A:=z.call.archive) hlog hp hx .nil g
  obtain ⟨u,b⟩ := ready ids hc
  have l := idx 8 (num (raw k N)) (env:=g) rfl
  have m := idx 7 (num N.size) (env:=g) rfl
  have pivot : BitYSetup.get e 1=p := by
    change v.right.left.right.left=p
    rw [out]
    rfl
  have pay : BitYSetup.get e 0=x := by
    change v.right.left.right.right=x
    rw [out]
    rfl
  have head := idx 4 (.pair (BitYSetup.get e 4) (.pair p .nil)) (env:=g)
    (congrArg (fun j=>T.pair (BitYSetup.get e 4) (.pair j .nil)) pivot)
  have bits := idx 0 x (env:=g) pay
  exact ⟨u,(Within.app .lam (.app (.app (.app (.app .lam l .lam) m .lam) head .lam)
    bits c) b).mono (by unfold subtotal; omega)⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.supply
