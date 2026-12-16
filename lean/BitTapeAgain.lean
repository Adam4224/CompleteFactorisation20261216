module

public import BitTapeStatusTag

@[expose] public section

/-! Direct repetition for a total machine that leaves its input layout
unchanged on a miss. The deadline is used in the proof only. -/
noncomputable section
namespace BitTape.Again
open Watch (ticks ticks_le ticks_min keep)
open Retry (good nextStream)
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool)

def machine (q : Q) : Machine I Cell Q where
  stop := keep M accept
  ask i v := if M.stop i then false else M.ask i v
  table i v b := if M.stop i then (q,fun _ => .stay) else M.table i v b

variable (x : State I Cell Q) (n : ℕ)

structure Ready : Prop where
  zero : x.cursor=0
  done : ∀ w, M.stop (M.after x n w).control=true
  reset : ∀ w, ¬good M accept x n w → (M.after x n w).tapes=x.tapes

theorem next (q : Q) (w : Stream) (s : State I Cell Q) (h : M.stop s.control=false) :
    (machine M accept q).next w s=M.next w s := by
  simp [machine,Machine.next,keep,h]

theorem through (q : Q) (w : Stream) (u : ℕ) (le : u≤ticks M w x n) :
    (machine M accept q).after x u w = M.after x u w := by
  induction u with
  | zero => rfl
  | succ u ih =>
    unfold Machine.after at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (M.next w),ih (by omega)]
    exact next M accept q w _ (Watch.ticks_live M w x n u le)

theorem at_end (q : Q) (w : Stream) :
    (machine M accept q).after x (ticks M w x n) w=M.after x n w :=
  (through M accept x n q w _ le_rfl).trans (Watch.ticks_eq _ _ _ _)

theorem pass (q : Q) (w : Stream) (hit : good M accept x n w) :
    (machine M accept q).Halts w x (M.after x n w) (ticks M w x n) :=
  Machine.AtMost.halts ⟨_,le_rfl,at_end M accept x n q w⟩ hit

variable {M accept x n} (h : Ready M accept x n)
include h

theorem Ready.reset_eq (w : Stream) (miss : ¬good M accept x n w) :
    (machine M accept x.control).after x (ticks M w x n+1) w=x.offset (M.after x n w).cursor := by
  let y := M.after x n w
  have bad : (machine M accept x.control).stop y.control=false := Bool.eq_false_iff.mpr miss
  have eq : (machine M accept x.control).after x (ticks M w x n+1) w=
      (machine M accept x.control).next w y :=
    (Function.iterate_succ_apply' _ _ _).trans (congrArg _ (at_end _ _ _ _ _ w))
  rw [eq,Machine.next,bad]
  simp only [machine,y,h.done w,h.reset w miss,ite_true,Bool.false_eq_true,ite_false]
  unfold State.offset
  rw [h.zero]
  rfl

theorem Ready.resumed (w : Stream) (u : ℕ) (miss : ¬good M accept x n w) :
    let R := machine M accept x.control
    R.after x (u+(ticks M w x n+1)) w =
      (R.after x u (nextStream M x n w)).offset (M.after x n w).cursor := by
  let R := machine M accept x.control
  change R.after _ _ _ = _
  have eq := h.reset_eq w miss
  unfold Machine.after at eq ⊢
  rw [Function.iterate_add_apply,eq]
  exact R.after_offset _ _ _ _

theorem Ready.affine :
    Retry.Affine M accept x n (machine M accept x.control) x 1 1 := by
  let R := machine M accept x.control
  constructor
  · intro w hw d
    have e : R.stop (R.after x (ticks M w x n) w).control=true := by
      rw [show R.after x (ticks M w x n) w=_ from at_end _ _ _ _ _ _]
      exact hw
    exact (ticks_min R w x e).trans (by omega)
  · intro w miss d
    let v := nextStream M x n w
    let t := ticks R v x d
    have bd : ticks R w x d ≤ t+(ticks M w x n+1) := by
      by_cases early : t<d
      · apply ticks_min
        rw [h.resumed w t miss]
        exact Watch.ticks_early R v x early
      · exact (ticks_le _ _ _ _).trans (by omega)
    change ticks R _ _ _ ≤ _ + _ + t
    omega

end BitTape.Again
#print axioms BitTape.Again.Ready.affine
