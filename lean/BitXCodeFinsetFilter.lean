module

public import BitXCodeFinsetRange
public import BitXCodeNatCompare
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Filtering and counting the stored list. A strict upper interval of
finite indices is obtained by the same filter on its bounded enumeration. -/
namespace BitXCode
set_option autoImplicit false
universe u
variable {α : Type u}

def filterBody : T :=
  let rest := T.app .self (.snd .arg)
  .branch .arg (.literal .nil)
    (.branch (.app (.fst .outer) (.fst .arg)) rest (.mk (.fst .arg) rest))

def fsFilterCode : T := .lam (.lam filterBody)

theorem filter_eval (R : Rel α) (p : α → Prop) (d : DecidablePred p)
    (fn cap : T) (h : Arrow R (fun a => RD (p a)) d fn)
    {xs : List α} {v : T} (r : RL R xs v) :
    ∃ y, Eval filterBody (.pair v (.pair filterBody (.pair fn cap))) y ∧
      RL R (xs.filter (fun a => @decide (p a) (d a))) y := by
  induction xs generalizing v with
  | nil =>
    change v = .nil at r
    subst v
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨x,t,rfl,hx,ht⟩ := r
    obtain ⟨u,eu,hu⟩ := ih ht
    obtain ⟨_,e,rfl⟩ := h a x hx
    rw [List.filter_cons]
    cases z : @decide (p a) (d a) <;> rw [z] at e
    · exact ⟨u,.yes .arg (.no (e.run (Eval.left .outer) (Eval.left .arg))
        (.app .self (Eval.right .arg) eu)),hu⟩
    · exact ⟨_,.yes .arg (.yes (e.run (Eval.left .outer) (Eval.left .arg))
        (.mk (Eval.left .arg) (.app .self (Eval.right .arg) eu))),x,u,rfl,hx,hu⟩

theorem finset_filter (R : Rel α) (p : α → Prop) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => RD (p a))) (fun _ =>
        Arrow (RFinset R) (fun _ => RFinset R))) (@Finset.filter α p) fsFilterCode ρ := by
  apply Realizes.lam
  intro d fn h
  apply Realizes.lam
  rintro ⟨_,hn⟩ t ⟨xs,e,ht⟩
  simp only [] at e
  subst_vars
  obtain ⟨y,ev,hy⟩ := filter_eval R p d fn _ h ht
  exact ⟨y,ev,_,rfl,hy⟩

def sizeOfListBody : T :=
  .branch .arg (.literal .nil) (.app succCode (.app .self (.snd .arg)))

theorem sizeOfList_eval {R : Rel α} (cap : T) {xs : List α} {v : T} (r : RL R xs v) :
    Eval sizeOfListBody (.pair v (.pair sizeOfListBody cap)) (num xs.length) := by
  induction xs generalizing v with
  | nil =>
    change v = .nil at r
    subst v
    rw [List.length_nil,num_zero]
    exact .no .arg .literal
  | cons a xs ih =>
    obtain ⟨x,t,rfl,hx,ht⟩ := r
    exact .yes .arg (succ_eval (.app .self (Eval.right .arg) (ih ht)))

theorem multiset_card (R : Rel α) (ρ : T) :
    Realizes (Arrow (RMulti R) (fun _ => RN)) (@Multiset.card α) (.lam sizeOfListBody) ρ := by
  apply Realizes.lam
  rintro _ t ⟨xs,rfl,ht⟩
  exact ⟨_,sizeOfList_eval _ ht,rfl⟩

theorem finset_card (R : Rel α) (ρ : T) :
    Realizes (Arrow (RFinset R) (fun _ => RN)) (@Finset.card α) (.lam sizeOfListBody) ρ := by
  apply Realizes.lam
  rintro ⟨_,hn⟩ t ⟨xs,e,ht⟩
  simp only [] at e
  subst_vars
  exact ⟨_,sizeOfList_eval _ ht,rfl⟩

def ioiCode : T := .lam (.lam
  (.app (.app fsFilterCode (.lam (.app (.app ltCode (.fst .outer)) .arg)))
    (.app rangeCode (.fst .outer))))

theorem finset_ioi (ρ : T) :
    Realizes (Arrow RN (fun n => Arrow (RF n) (fun _ => RFinset (RF n))))
      (fun n (i : Fin n) => Finset.Ioi i) ioiCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro i _ rfl
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext j; simp]
  have pred (e : T) :
      Realizes (Arrow (RF n) (fun j => RD (i < j))) (fun j => inferInstanceAs (Decidable (i < j)))
        (.lam (.app (.app ltCode (.fst .outer)) .arg)) (.pair (num i.val) e) := by
    apply Realizes.lam
    rintro j _ rfl
    exact ⟨_,lt_eval (Eval.left .outer) .arg,rfl⟩
  have univ (a b : T) :
      Realizes (RFinset (RF n)) Finset.univ (.app rangeCode (.fst .outer))
        (.pair (num i.val) (.pair a (.pair (num n) b))) := by
    exact (fin_fintype _).app (Realizes.of_eval (Eval.left .outer) rfl)
  exact ((finset_filter (RF n) (i < ·) _).app (pred _)).app (univ _ _)

end BitXCode
