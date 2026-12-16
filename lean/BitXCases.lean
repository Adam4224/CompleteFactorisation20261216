module

public import BitXData

@[expose] public section

namespace BitXCode
universe u v
variable {α : Type u}

def chooseCode : T := .lam (.lam (.lam
  (.branch (.fst (.snd (.snd .outer))) .arg (.fst .outer))))

theorem ite_rule (R : Rel α) (p : Prop) (ρ : T) :
    Realizes (Arrow (RD p) (fun _ => Arrow R (fun _ => Arrow R (fun _ => R))))
      (@ite α p) chooseCode ρ := by
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  intro x a ha
  apply Realizes.lam
  intro y b hb
  cases d with
  | isTrue h =>
    exact ⟨a,.yes (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer),ha⟩
  | isFalse h =>
    exact ⟨b,.no (Eval.left (Eval.right (Eval.right .outer))) .arg,hb⟩

def dchooseCode : T := .lam (.lam (.lam
  (.branch (.fst (.snd (.snd .outer))) (.app .arg (.literal .nil))
     (.app (.fst .outer) (.literal .nil)))))

theorem dite_rule (R : Rel α) (p : Prop) (ρ : T) :
    Realizes (Arrow (RD p) (fun _ =>
      Arrow (Arrow (Erased p) (fun _ => R)) (fun _ =>
      Arrow (Arrow (Erased (¬p)) (fun _ => R)) (fun _ => R)))) (@dite α p) dchooseCode ρ := by
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  intro pos a ha
  apply Realizes.lam
  intro neg b hb
  cases d with
  | isTrue h =>
    obtain ⟨y,ev,ok⟩ := ha h .nil rfl
    exact ⟨y,.yes (Eval.left (Eval.right (Eval.right .outer)))
      (ev.run (Eval.left .outer) .literal),ok⟩
  | isFalse h =>
    obtain ⟨y,ev,ok⟩ := hb h .nil rfl
    exact ⟨y,.no (Eval.left (Eval.right (Eval.right .outer))) (ev.run .arg .literal),ok⟩

theorem decide_rule (p : Prop) (ρ : T) :
    Realizes (Arrow (RD p) (fun _ => RB)) (@decide p) (.lam .arg) ρ := by
  apply Realizes.lam
  intro d x h
  exact ⟨_,.arg,h⟩

def boolRecCode : T := .lam (.lam (.lam
  (.branch .arg (.fst (.snd (.snd .outer))) (.fst .outer))))

theorem bool_rec {motive : Bool → Sort v} (R : ∀ b, Rel (motive b)) (ρ : T) :
    Realizes (Arrow (R false) (fun _ => Arrow (R true) (fun _ => Arrow RB R)))
      (@Bool.rec motive) boolRecCode ρ := by
  apply Realizes.lam
  intro no x hx
  apply Realizes.lam
  intro yes y hy
  apply Realizes.lam
  rintro b _ rfl
  cases b
  · exact ⟨_,.no .arg (Eval.left (Eval.right (Eval.right .outer))),hx⟩
  · exact ⟨_,.yes .arg (Eval.left .outer),hy⟩

def optionRecCode : T := .lam (.lam (.lam
  (.branch .arg (.fst (.snd (.snd .outer))) (.app (.fst .outer) (.fst .arg)))))

theorem option_rec (R : Rel α) {motive : Option α → Sort v}
    (Q : ∀ a, Rel (motive a)) (ρ : T) :
    Realizes (Arrow (Q none) (fun _ =>
      Arrow (Arrow R (fun a => Q (some a))) (fun _ => Arrow (RO R) Q)))
      (@Option.rec α motive) optionRecCode ρ := by
  apply Realizes.lam
  intro no x hx
  apply Realizes.lam
  intro yes y hy
  apply Realizes.lam
  intro o t ht
  cases o with
  | none =>
    change t = .nil at ht
    subst t
    exact ⟨x,.no .arg (Eval.left (Eval.right (Eval.right .outer))),hx⟩
  | some a =>
    obtain ⟨v,rfl,hv⟩ := ht
    obtain ⟨w,ev,hw⟩ := hy a v hv
    exact ⟨w,.yes .arg (ev.run (Eval.left .outer) (Eval.left .arg)),hw⟩

def listRecCode : T := .lam (.lam (.lam
  (.branch .arg (.fst (.snd (.snd .outer)))
    (.app (.app (.app (.fst .outer) (.fst .arg)) (.snd .arg)) (.app .self (.snd .arg))))))

theorem list_rec (R : Rel α) {motive : List α → Sort v}
    (Q : ∀ a, Rel (motive a)) (ρ : T) :
    Realizes (Arrow (Q []) (fun _ =>
      Arrow (Arrow R (fun a => Arrow (RL R) (fun xs =>
        Arrow (Q xs) (fun _ => Q (a :: xs))))) (fun _ => Arrow (RL R) Q)))
      (@List.rec α motive) listRecCode ρ := by
  apply Realizes.lam
  intro base x hx
  apply Realizes.lam
  intro next y hy
  apply Realizes.lam
  intro xs t ht
  induction xs generalizing t with
  | nil =>
    change t = .nil at ht
    subst t
    exact ⟨x,.no .arg (Eval.left (Eval.right (Eval.right .outer))),hx⟩
  | cons a xs ih =>
    obtain ⟨v,w,rfl,hv,hw⟩ := ht
    obtain ⟨u,ev,hu⟩ := ih w hw
    obtain ⟨g,eg,hg⟩ := hy a v hv
    obtain ⟨z,ez,hz⟩ := hg xs w hw
    obtain ⟨l,el,hl⟩ := hz _ u hu
    exact ⟨l,.yes .arg
      (el.run (ez.run (eg.run (Eval.left .outer) (Eval.left .arg)) (Eval.right .arg))
        (.app .self (Eval.right .arg) ev)),hl⟩

end BitXCode
