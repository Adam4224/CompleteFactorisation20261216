module

public import BitXData

@[expose] public section

/-! Sequential lookup in the linked representation. The cursor advances
only while another cell exists. An out-of-range lookup therefore touches
at most the stored list, irrespective of the numerical index. -/
namespace BitXCode
set_option autoImplicit false
universe u
variable {α : Type u}

def getListBody : T :=
  let xs := T.fst .arg
  let n := T.snd .arg
  .branch xs (.literal .nil) (.branch n (.mk (.fst xs) (.literal .nil))
    (.app .self (.mk (.snd xs) (.app predCode n))))

def getListCall : T := .app (.lam getListBody) (.mk (.fst .outer) .arg)

theorem getList_eval {R : Rel α} {xs : List α} {x : T} (hx : RL R xs x) (i : ℕ) (cap : T) :
    ∃ u, Eval getListBody (.pair (.pair x (num i)) (.pair getListBody cap)) u ∧
      RO R xs[i]? u := by
  induction xs generalizing i x with
  | nil =>
    change x = .nil at hx
    subst x
    rw [List.getElem?_nil]
    exact ⟨_,.no (Eval.left .arg) .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨y,t,rfl,hy,ht⟩ := hx
    cases i with
    | zero =>
      rw [num_zero,List.getElem?_cons_zero]
      exact ⟨_,.yes (Eval.left .arg) (.no (Eval.right .arg)
        (.mk (Eval.left (Eval.left .arg)) .literal)),y,rfl,hy⟩
    | succ i =>
      obtain ⟨u,e,h⟩ := ih ht i
      rw [List.getElem?_cons_succ]
      have dec {c : T} : Eval (.app predCode (.snd .arg))
          (.pair (.pair (.pair y t) (num (i+1))) c) (num i) := by
        simpa only [Nat.add_sub_cancel] using
          pred_eval (Eval.right (Eval.arg (x := .pair (.pair y t) (num (i+1))) (f := c)))
      exact ⟨u,.yes (Eval.left .arg) (Eval.positive (Eval.right .arg) (Nat.succ_pos i)
        (.app .self (.mk (Eval.right (Eval.left .arg)) dec) e)),h⟩

theorem list_getElem? (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => Arrow RN (fun _ => RO R)))
      (fun (xs : List α) (i : ℕ) => xs[i]?) (.lam (.lam getListCall)) ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  rintro i _ rfl
  obtain ⟨u,e,h⟩ := getList_eval hx i _
  exact ⟨u,.app .lam (.mk (Eval.left .outer) .arg) e,h⟩

theorem list_getInternal (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => Arrow RN (fun _ => RO R)))
      (@List.get?Internal α) (.lam (.lam getListCall)) ρ := list_getElem? _ _

theorem list_get (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun xs => Arrow (RF xs.length) (fun _ => R)))
      (@List.get α) (.lam (.lam (.fst getListCall))) ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  rintro i _ rfl
  obtain ⟨_,e,h⟩ := getList_eval hx i.val _
  rw [List.getElem?_eq_getElem i.isLt] at h
  obtain ⟨v,rfl,hv⟩ := h
  exact ⟨v,Eval.left (.app .lam (.mk (Eval.left .outer) .arg) e),hv⟩

theorem list_getElem (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun xs => Arrow RN (fun i =>
      Arrow (Erased (i < xs.length)) (fun _ => R))))
      (fun (xs : List α) (i : ℕ) (h : i < xs.length) => xs[i])
      (.lam (.lam (.lam (.fst (.app (.lam getListBody) (.mk (index 2) (index 1))))))) ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro hi _ _
  obtain ⟨_,e,h⟩ := getList_eval hx i _
  rw [List.getElem?_eq_getElem hi] at h
  obtain ⟨v,rfl,hv⟩ := h
  exact ⟨v,Eval.left (.app .lam (.mk (lookup_frame 2 _ rfl) (lookup_frame 1 _ rfl)) e),hv⟩

def getListD : T := .lam (.lam (.lam (.app
  (.lam (.branch .arg (.fst .outer) (.fst .arg)))
  (.app (.lam getListBody) (.mk (index 2) (index 1))))))

theorem list_getD (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => Arrow RN (fun _ => Arrow R (fun _ => R))))
      (@List.getD α) getListD ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro default y hy
  obtain ⟨u,e,h⟩ := getList_eval hx i _
  rw [List.getD]
  cases eq : xs[i]? with
  | none =>
    rw [eq] at h
    change u = .nil at h
    subst u
    exact ⟨y,.app .lam (.app .lam (.mk (lookup_frame 2 _ rfl) (lookup_frame 1 _ rfl)) e)
      (.no .arg (Eval.left .outer)),hy⟩
  | some a =>
    rw [eq] at h
    obtain ⟨v,rfl,hv⟩ := h
    exact ⟨v,.app .lam (.app .lam (.mk (lookup_frame 2 _ rfl) (lookup_frame 1 _ rfl)) e)
      (.yes .arg (Eval.left .arg)),hv⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.list_getElem
