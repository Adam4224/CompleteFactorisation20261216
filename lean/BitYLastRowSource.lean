module

public import BitYLastJobs

@[expose] public section

/-! Recover the exact public debit and the input to the scalar phase
from the installed archive and the semantics of the backend. -/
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

open BitYPre (add_apply mul_apply)
open BitYSetup (get)
open LiteralSelectedRows (absolute)


open BitYFlag (RFamily ROutcome)
open BitPublicBackendReserve (public_ceiling)
variable (z : Final k N) {s : Stage k N} {ids y : T}

noncomputable def outcome :=
  let _ := z.call.nz
  BitPublicBackendClock.runRows 0 z.call.archive z.call.F z.call.ids

theorem bound_outcome : (outcome z).2 ≤ budget z := by
  let _ := z.call.nz
  have h := public_ceiling 0 z.call.archive z.call.F z.call.ids
  unfold budget BitPublicBackendReserve.budget
  dsimp only
  exact h.trans (by unfold BitYBackend.Call.ids; omega)

theorem rows_semantics
    (r : Response N N.size (source s.v) y)
    (reached : ∃ t, source s.v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t))
    (from_log : let _ := s.v.nz; z.call.archive.privateRows=numericalRows k N s.v.log)
    (hi : RL (RIndex z.call.archive) z.call.ids ids) :
    Realizes (RP (ROutcome N (RZ N)) RN) (outcome z) runPublic (push ids remaining (frame s y)) := by
  let _ := s.v.nz
  obtain ⟨t,eq⟩ := reached
  rw [eq] at r
  obtain ⟨_,rfl,v,w,rfl,h,_⟩ := r
  obtain ⟨f,_,out,hf,p,x,rfl,hp,hx⟩ := h.2.1
  let e := lastEnv s.r v s.ρ
  have a : get e 4=s.x := s.head.log
  have hlog : RRows (raw k N) z.call.archive.privateRows (get e 4) := by
    rw [a,from_log]
    exact BitYFlagSolve.log_repr s.hx
  have pivot : get e 1=p := by
    change v.right.left.right.left=p
    rw [out]
    rfl
  have fam : get e 2=f := by
    change v.right.left.left=f
    rw [out]
    rfl
  let g := push ids remaining (input k N e)
  have n : Realizes RN N (index 10) g := ⟨_,(idx 10 (num N) (env:=g) rfl).value,rfl⟩
  have d : Realizes RN (raw k N) (index 9) g := ⟨_,(idx 9 (num (raw k N)) (env:=g) rfl).value,rfl⟩
  have m : Realizes RN N.size (index 8) g := ⟨_,(idx 8 (num N.size) (env:=g) rfl).value,rfl⟩
  have u : Realizes RN 0 (index 6) g := ⟨_,(idx 6 (num 0) (env:=g) rfl).value,rfl⟩
  have compiled := ((((YPrograms.correct.BitPublicBackendClock.runRows g).app n).app d).app m).app u
  have ar := idx 5 (.pair (get e 4) (.pair p .nil)) (env:=g)
    (congrArg (fun j=>T.pair (get e 4) (.pair j .nil)) pivot)
  have l := compiled.app (a:=z.call.archive) ⟨_,ar.value,hlog,hp,trivial⟩
  have b := l.app (a:=z.call.F) ⟨_,(idx 4 f (env:=g) fam).value,hf⟩
  exact b.app (a:=z.call.ids) ⟨_,(idx 0 ids (env:=g) rfl).value,hi⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.rows_semantics
