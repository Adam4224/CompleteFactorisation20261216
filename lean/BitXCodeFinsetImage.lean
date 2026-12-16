module

public import BitXCodeFinset
public import Mathlib.Data.Finset.Image

@[expose] public section

/-!
Explicit scan for the small list-based supports of the inspector. Maps
retain the traversal order. List.dedup keeps the last occurrence, exactly
as in the pinned library. This implementation can make quadratically many
equality calls. It supplies no large-table price assumption.
-/
namespace BitXCode
set_option autoImplicit false
universe u v
variable {α : Type u} {β : Type v}

def RDecEq (R : Rel α) : Rel (DecidableEq α) :=
  Arrow R (fun a => Arrow R (fun b => RD (a = b)))

def occursBody : T :=
  let xs := T.fst .arg
  let ctx := T.snd .arg
  .branch xs (.literal .nil)
    (.branch (.app (.app (.snd ctx) (.fst ctx)) (.fst xs))
      (.app .self (.mk (.snd xs) ctx)) (.literal (.bit true)))

theorem occurs_eval {R : Rel α} [d : DecidableEq α] {eq : T} (h : RDecEq R d eq)
    {a : α} {x : T} (ha : R a x) (cap : T) {xs : List α} {v : T} (rep : RL R xs v) :
    Eval occursBody (.pair (.pair v (.pair x eq)) (.pair occursBody cap))
      (.bit (decide (a ∈ xs))) := by
  induction xs generalizing v with
  | nil =>
    change v = .nil at rep
    subst v
    rw [decide_eq_false (List.not_mem_nil (a := a))]
    exact .no (Eval.left .arg) .literal
  | cons b xs ih =>
    obtain ⟨y,t,rfl,hb,ht⟩ := rep
    obtain ⟨f,ef,hf⟩ := h a x ha
    obtain ⟨_,ev,rfl⟩ := hf b y hb
    by_cases e : a = b
    · rw [decide_eq_true e] at ev
      rw [decide_eq_true (List.mem_cons.mpr (.inl e))]
      exact .yes (Eval.left .arg)
        (.yes (ev.run (ef.run (Eval.right (Eval.right .arg)) (Eval.left (Eval.right .arg)))
          (Eval.left (Eval.left .arg))) .literal)
    · rw [decide_eq_false e] at ev
      rw [show decide (a ∈ b :: xs) = decide (a ∈ xs) by
        apply decide_eq_decide.mpr; simp [e]]
      exact .yes (Eval.left .arg)
        (.no (ev.run (ef.run (Eval.right (Eval.right .arg)) (Eval.left (Eval.right .arg)))
          (Eval.left (Eval.left .arg)))
          (.app .self (.mk (Eval.right (Eval.left .arg)) (Eval.right .arg)) (ih ht)))

def dedupBody : T :=
  let tail := T.app .self (.snd .arg)
  let occurs := T.app (.lam occursBody) (.mk (.snd .arg) (.mk (.fst .arg) (.fst .outer)))
  .branch .arg (.literal .nil) (.branch occurs (.mk (.fst .arg) tail) tail)

def fsDedup : T := .lam (.lam dedupBody)

theorem dedup_eval {R : Rel α} [d : DecidableEq α] {eq : T} (h : RDecEq R d eq)
    (cap : T) {xs : List α} {v : T} (rep : RL R xs v) :
    ∃ u, Eval dedupBody (.pair v (.pair dedupBody (.pair eq cap))) u ∧ RL R xs.dedup u := by
  induction xs generalizing v with
  | nil =>
    change v = .nil at rep
    subst v
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨x,t,rfl,ha,ht⟩ := rep
    obtain ⟨u,eu,hu⟩ := ih ht
    have ev := occurs_eval h ha (.pair (.pair x t) (.pair dedupBody (.pair eq cap))) ht
    by_cases e : a ∈ xs
    · rw [decide_eq_true e] at ev
      rw [List.dedup_cons_of_mem e]
      exact ⟨u,.yes .arg
        (.yes (.app .lam (.mk (Eval.right .arg) (.mk (Eval.left .arg) (Eval.left .outer))) ev)
          (.app .self (Eval.right .arg) eu)),hu⟩
    · rw [decide_eq_false e] at ev
      rw [List.dedup_cons_of_notMem e]
      exact ⟨_,.yes .arg
        (.no (.app .lam (.mk (Eval.right .arg) (.mk (Eval.left .arg) (Eval.left .outer))) ev)
          (.mk (Eval.left .arg) (.app .self (Eval.right .arg) eu))),_,_,rfl,ha,hu⟩

theorem list_dedup (R : Rel α) (ρ : T) :
    Realizes (Arrow (RDecEq R) (fun _ => Arrow (RL R) (fun _ => RL R)))
      (@List.dedup α) fsDedup ρ := by
  apply Realizes.lam
  intro d eq h
  apply Realizes.lam
  intro xs t ht
  exact dedup_eval (d := d) h _ ht

theorem multiset_dedup (R : Rel α) (ρ : T) :
    Realizes (Arrow (RDecEq R) (fun _ => Arrow (RMulti R) (fun _ => RMulti R)))
      (@Multiset.dedup α) fsDedup ρ := by
  apply Realizes.lam
  intro d eq h
  apply Realizes.lam
  rintro _ t ⟨xs,rfl,ht⟩
  obtain ⟨u,e,r⟩ := dedup_eval (d := d) h _ ht
  exact ⟨u,e,_,rfl,r⟩

theorem list_toFinset (R : Rel α) (ρ : T) :
    Realizes (Arrow (RDecEq R) (fun _ => Arrow (RL R) (fun _ => RFinset R)))
      (@List.toFinset α) fsDedup ρ := by
  apply Realizes.lam
  intro d eq h
  apply Realizes.lam
  intro xs t ht
  obtain ⟨u,e,r⟩ := dedup_eval (d := d) h _ ht
  exact ⟨u,e,_,rfl,r⟩

theorem multiset_toFinset (R : Rel α) (ρ : T) :
    Realizes (Arrow (RDecEq R) (fun _ => Arrow (RMulti R) (fun _ => RFinset R)))
      (@Multiset.toFinset α) fsDedup ρ := by
  obtain ⟨v,ev,h⟩ := multiset_dedup R ρ
  refine ⟨v,ev,?_⟩
  intro d eq hd
  obtain ⟨g,eg,hg⟩ := h d eq hd
  exact ⟨g,eg,fun x u hx => hg x u hx⟩

def fsMapBody : T := .branch .arg (.literal .nil)
  (.mk (.app (.fst .outer) (.fst .arg)) (.app .self (.snd .arg)))

def fsMap : T := .lam (.lam fsMapBody)

theorem fsMap_eval {R : Rel α} {S : Rel β} {f : α → β} {fn : T}
    (h : Arrow R (fun _ => S) f fn) (cap : T) {xs : List α} {v : T} (r : RL R xs v) :
    ∃ u, Eval fsMapBody (.pair v (.pair fsMapBody (.pair fn cap))) u ∧ RL S (xs.map f) u := by
  induction xs generalizing v with
  | nil =>
    change v = .nil at r
    subst v
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨x,t,rfl,hx,ht⟩ := r
    obtain ⟨u,eu,hu⟩ := ih ht
    obtain ⟨y,ey,hy⟩ := h a x hx
    exact ⟨_,.yes .arg (.mk (ey.run (Eval.left .outer) (Eval.left .arg))
      (.app .self (Eval.right .arg) eu)),_,_,rfl,hy,hu⟩

theorem list_map (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => S)) (fun _ => Arrow (RL R) (fun _ => RL S)))
      (@List.map α β) fsMap ρ := by
  apply Realizes.lam
  intro f fn h
  apply Realizes.lam
  intro xs t ht
  exact fsMap_eval h _ ht

theorem multiset_map (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => S)) (fun _ => Arrow (RMulti R) (fun _ => RMulti S)))
      (@Multiset.map α β) fsMap ρ := by
  apply Realizes.lam
  intro f fn h
  apply Realizes.lam
  rintro _ t ⟨xs,rfl,ht⟩
  obtain ⟨u,e,r⟩ := fsMap_eval h _ ht
  exact ⟨u,e,_,rfl,r⟩

def fsImage : T := .lam (.lam (.lam (.app (.app fsDedup (index 2))
  (.app (.app fsMap (index 1)) .arg))))

theorem finset_image (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (RDecEq S) (fun _ => Arrow (Arrow R (fun _ => S)) (fun _ =>
      Arrow (RFinset R) (fun _ => RFinset S)))) (@Finset.image α β) fsImage ρ := by
  apply Realizes.lam
  intro d eq hd
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro s t ht
  exact ((multiset_toFinset S _).app (Realizes.of_eval (lookup_frame 2 eq rfl) hd)).app
    (((multiset_map R S _).app (Realizes.of_eval (lookup_frame 1 fn rfl) hf)).app
      (Realizes.of_eval (a := s.val) .arg ht))

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.finset_image
