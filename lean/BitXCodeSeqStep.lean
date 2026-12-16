module

public import BitXCodeNatAdd
public import BitXData
public import BitProbePaidLoops
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The two outcomes without a head do not invoke the tail. In the
success case the tail is bound once and the charge is combined even
when a later draw fails. -/
namespace BitXCode
open BitProbePaidLoops
open BitProbePaidLoops (step)
set_option autoImplicit false
set_option maxRecDepth 10000

abbrev RRun {α : Type} (R : Rel α) := RP (RO (RP (RO R) (RL RB))) RN

def paidMergeBody : T :=
  let t := T.fst .arg
  let f := T.fst (.snd .arg)
  let fee := T.snd (.snd .arg)
  let o := T.fst t
  let pair := T.fst o
  let v := T.fst pair
  let last := T.snd pair
  let good := T.mk (.mk (.mk (.app f (.fst v)) (.literal .nil)) last) (.literal .nil)
  .mk (.branch o o (.branch v o good)) (.app (.app addCode fee) (.snd t))

private theorem paid_merge {β γ : Type} {S : Rel β} {Q : Rel γ}
    {t : Run β} {f : β → γ} {k : ℕ} {u v ρ : T} (ht : RRun S t u)
    (hf : Arrow S (fun _=>Q) f v) :
    Realizes (RRun Q)
      (t.1.map (fun (w,last)=>(w.map f,last)),k+t.2)
      paidMergeBody (.pair (.pair u (.pair v (num k))) (.pair paidMergeBody ρ)) := by
  obtain ⟨_,_,rfl,h,rfl⟩ := ht
  rcases t with ⟨_|⟨_|b,last⟩,cost⟩
  · change _ = T.nil at h
    subst_vars
    exact ⟨_,.mk (.no (Eval.left (Eval.left .arg)) (Eval.left (Eval.left .arg)))
      (add_eval (Eval.right (Eval.right .arg)) (Eval.right (Eval.left .arg))),_,_,rfl,rfl,rfl⟩
  · obtain ⟨_,rfl,_,w,rfl,hv,hw⟩ := h
    change _ = T.nil at hv
    subst_vars
    exact ⟨_,.mk (.yes (Eval.left (Eval.left .arg))
      (.no (Eval.left (Eval.left (Eval.left (Eval.left .arg)))) (Eval.left (Eval.left .arg))))
      (add_eval (Eval.right (Eval.right .arg)) (Eval.right (Eval.left .arg))),
      _,_,rfl,⟨_,rfl,_,_,rfl,rfl,hw⟩,rfl⟩
  · obtain ⟨_,rfl,_,w,rfl,⟨x,rfl,hx⟩,hw⟩ := h
    obtain ⟨y,ey,hy⟩ := hf b x hx
    exact ⟨_,.mk (.yes (Eval.left (Eval.left .arg))
      (.yes (Eval.left (Eval.left (Eval.left (Eval.left .arg))))
        (.mk (.mk (.mk (ey.run (Eval.left (Eval.right .arg))
          (Eval.left (Eval.left (Eval.left (Eval.left (Eval.left .arg)))))) .literal)
          (Eval.right (Eval.left (Eval.left (Eval.left .arg))))) .literal)))
      (add_eval (Eval.right (Eval.right .arg)) (Eval.right (Eval.left .arg))),
      _,_,rfl,⟨_,rfl,_,_,rfl,⟨_,rfl,hy⟩,hw⟩,rfl⟩

def paidStepBody : T :=
  let d := index 2
  let o := T.fst d
  let pair := T.fst o
  let v := T.fst pair
  let rest := T.snd pair
  let fee := T.app succCode (.snd d)
  let done := T.mk o fee
  .branch o done (.branch v done
    (.app (.lam paidMergeBody) (.mk (.app (index 1) rest) (.mk (.app .arg (.fst v)) fee))))

def paidStepCode : T := .lam (.lam (.lam paidStepBody))

theorem paid_step {α β γ : Type} (R : Rel α) (S : Rel β) (Q : Rel γ) (ρ : T) :
    Realizes (Arrow (RRun R) (fun _=>Arrow (Arrow (RL RB) (fun _=>RRun S)) (fun _=>
      Arrow (Arrow R (fun _=>Arrow S (fun _=>Q))) (fun _=>RRun Q))))
      (@step α β γ) paidStepCode ρ := by
  apply Realizes.lam
  rintro d _ ⟨o,_,rfl,ho,rfl⟩
  apply Realizes.lam
  intro tail tv ht
  apply Realizes.lam
  intro attach av ha
  let cap := T.pair av (.pair paidStepBody (.pair tv (.pair (.lam paidStepBody)
    (.pair (.pair o (num d.2)) (.pair (.lam (.lam paidStepBody)) ρ)))))
  have de : Eval (index 2) cap (.pair o (num d.2)) := lookup_frame 2 _ rfl
  rcases d with ⟨_|⟨_|a,rest⟩,cost⟩
  · change o = .nil at ho
    subst o
    exact ⟨_,.no de.left (.mk de.left (succ_eval de.right)),_,_,rfl,rfl,rfl⟩
  · obtain ⟨_,rfl,_,w,rfl,hv,hw⟩ := ho
    change _ = T.nil at hv
    subst_vars
    exact ⟨_,.yes de.left (.no de.left.left.left (.mk de.left (succ_eval de.right))),
      _,_,rfl,⟨_,rfl,_,_,rfl,rfl,hw⟩,rfl⟩
  · obtain ⟨_,rfl,_,w,rfl,⟨x,rfl,hx⟩,hw⟩ := ho
    obtain ⟨u,eu,hu⟩ := ht rest w hw
    obtain ⟨v,ev,hv⟩ := ha a x hx
    obtain ⟨z,ez,hz⟩ := paid_merge (ρ:=cap) (k:=cost+1) hu hv
    exact ⟨z,.yes de.left (.yes de.left.left.left (.app .lam
      (.mk (eu.run (lookup_frame 1 tv rfl) de.left.left.right)
        (.mk (ev.run .arg de.left.left.left.left) (succ_eval de.right))) ez)),hz⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.paid_step
