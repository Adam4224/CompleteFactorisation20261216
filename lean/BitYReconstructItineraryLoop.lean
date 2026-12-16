module

public import BitYReconstructItineraryStep

@[expose] public section

/-! Bind the slot reader to the supplied field closure. The bit
length premise is inherited only on a reached prefix. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open NativeMixedLedger (Family Archive FieldSlot)
open BitYFamily (slot)
open MainInternalChildLoop (Outcome)
open BitPublicBackendClock (fieldRun itineraryRun)
open BitPublicModularClock (unitTicks)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
variable {n k raw A B U : ℕ} {F : Family n k} {archive : Archive raw k}
variable {ids : List archive.Row} {js : List (FieldSlot k)} {z : ZMod n} {f : T}

namespace Itinerary
variable {c : ℕ} {j : FieldSlot k} {out : Outcome n (ZMod n)}

theorem enter {r : Outcome n (ZMod n) × ℕ} {W : ℕ}
    (hc : Call f (slot j) (encode n (out,c)) (U*(c+1)))
    (body : Within dispatch (push (encode n (out,c)) dispatch (frame A f (j::js) z))
      (encode n r) W) :
    Within walk (frame A f (j::js) z) (encode n r) (U*(c+1)+W+20) := by
  have arg := Within.arg (x:=input (j::js) z) (f:=.pair walk (capture A n f))
  have cap := Within.outer (x:=input (j::js) z) (f:=walk) (ρ:=capture A n f)
  have fld := hc.run cap.right.right arg.left.left
  exact (Within.yes arg.left (Within.app Within.lam fld body)).mono (by omega)

theorem dispatch_stop (short : ∀ v, out ≠ .row v) (le : (c+A+1).size ≤ B) :
    Within dispatch (push (encode n (out,c)) dispatch (frame A f (j::js) z))
      (encode n (out,c+A+1)) (100*B+80) := by
  have arg := Within.arg (x:=encode n (out,c)) (f:=.pair dispatch (frame A f (j::js) z))
  have res := halt_run (f:=f) (j:=j) (js:=js) (z:=z) (out:=out) le
  cases out with
  | failed => exact (Within.no arg.left.left res).mono (by omega)
  | factor _ _ => exact (Within.yes arg.left.left (Within.yes arg.left.left.right res)).mono (by omega)
  | row v => exact (short v rfl).elim

theorem skip (short : ∀ v, out ≠ .row v) (le : (c+A+1).size ≤ B)
    (hc : Call f (slot j) (encode n (out,c)) (U*(c+1))) :
    Within walk (frame A f (j::js) z) (encode n (out,c+A+1))
      (itineraryWork B n U*((c+A+1)+1)) := by
  refine (enter hc (dispatch_stop short le)).mono ?_
  have b : U ≤ itineraryWork B n U := by unfold itineraryWork; omega
  have a := Nat.mul_le_mul b (show c+1 ≤ c+A+1 by omega)
  rw [Nat.mul_succ (itineraryWork B n U)]
  have w : 100*B+100 ≤ itineraryWork B n U := by unfold itineraryWork; omega
  omega

theorem continue_row {v : ZMod n} {r : Outcome n (ZMod n) × ℕ}
    (pos : 0<n) (le : (c+r.2+unitTicks A n).size ≤ B)
    (hc : Call f (slot j) (encode n (.row v,c)) (U*(c+1)))
    (ih : Within walk (frame A f js (z*v)) (encode n r) (itineraryWork B n U*(r.2+1))) :
    Within walk (frame A f (j::js) z) (encode n (r.1,c+r.2+unitTicks A n))
      (itineraryWork B n U*(c+r.2+unitTicks A n+1)) := by
  have arg := Within.arg (x:=encode n (.row v,c)) (f:=.pair dispatch (frame A f (j::js) z))
  have q := next_run (j:=j) pos le ih
  refine (enter hc (Within.yes arg.left.left (Within.no arg.left.left.right q))).mono ?_
  have b : U ≤ itineraryWork B n U := by unfold itineraryWork; omega
  have a := Nat.mul_le_mul_right c b
  have u : 1 ≤ unitTicks A n := (Nat.succ_pos _).trans_le (unit_width A n)
  have pad := Nat.le_mul_of_pos_right (itineraryWork B n U) u
  have w : U+feeBook B+residueBasicCost n.size+160*B+76*n.size+300 ≤ itineraryWork B n U :=
    by unfold itineraryWork; omega
  rw [Nat.mul_succ U,Nat.mul_succ (itineraryWork B n U) r.2,Nat.mul_succ (itineraryWork B n U),
    Nat.mul_add (itineraryWork B n U) (c+r.2),Nat.mul_add (itineraryWork B n U) c]
  omega

def Fields (A : ℕ) (archive : Archive raw k) (F : Family n k) (ids : List archive.Row)
    (js : List (FieldSlot k)) (f : T) (U B : ℕ) :=
  ∀ j∈js, (fieldRun A archive F ids j).2.size ≤ B →
    Call f (slot j) (encode n (fieldRun A archive F ids j)) (U*((fieldRun A archive F ids j).2+1))

theorem loop (pos : 0<n) (fields : Fields A archive F ids js f U B)
    (fit : (itineraryRun A archive F ids js z).2.size ≤ B) :
    Within walk (frame A f js z) (encode n (itineraryRun A archive F ids js z))
      (itineraryWork B n U*((itineraryRun A archive F ids js z).2+1)) := by
  induction js generalizing z with
  | nil =>
    rw [itineraryRun] at fit ⊢
    exact (done_run fit).mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  | cons j js ih =>
    have call := fields j List.mem_cons_self
    have tail : Fields A archive F ids js f U B := fun v mem=>fields v (List.mem_cons_of_mem _ mem)
    rw [itineraryRun] at fit ⊢
    generalize h : fieldRun A archive F ids j = result at fit call ⊢
    obtain ⟨out,c⟩ := result
    cases out with
    | failed =>
      change (c+A+1).size≤B at fit
      exact skip (out:=.failed) (by simp) fit (call ((Nat.size_le_size (by omega : c ≤ c+A+1)).trans fit))
    | factor d hd =>
      change (c+A+1).size≤B at fit
      exact skip (out:=.factor d hd) (by simp) fit (call ((Nat.size_le_size (by omega : c ≤ c+A+1)).trans fit))
    | row v =>
      let r := itineraryRun A archive F ids js (z*v)
      change (c+r.2+unitTicks A n).size≤B at fit
      have sub {a : ℕ} (h : a ≤ c+r.2+unitTicks A n) : a.size≤B := (Nat.size_le_size h).trans fit
      exact continue_row (r:=r) (v:=v) pos fit (call (sub (by omega : c ≤ _)))
        (ih (z:=z*v) tail (sub (by omega : r.2 ≤ _)))

end Itinerary
end BitYReconstruct
#print axioms BitYReconstruct.Itinerary.loop
