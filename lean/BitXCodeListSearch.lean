module

public import BitXData

@[expose] public section

/-! Search and selection. The searches stop at the first match.
Filtering binds the head's optional result before visiting the tail. -/
namespace BitXCode
set_option autoImplicit false
universe u v
variable {α : Type u} {β : Type v}

def findBody : T :=
  .branch .arg (.literal .nil)
    (.branch (.app (.fst .outer) (.fst .arg))
      (.app .self (.snd .arg)) (.mk (.fst .arg) (.literal .nil)))

theorem list_find? (R : Rel α) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => RB)) (fun _ => Arrow (RL R) (fun _ => RO R)))
      (@List.find? α) (.lam (.lam findBody)) ρ := by
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro xs x hx
  induction xs generalizing x with
  | nil =>
    change x = .nil at hx
    subst x
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    obtain ⟨_,e,rfl⟩ := hf a u hu
    rw [List.find?]
    cases he : f a <;> rw [he] at e
    · obtain ⟨y,ey,hy⟩ := ih t ht
      exact ⟨y,.yes .arg (.no (e.run (Eval.left .outer) (Eval.left .arg))
        (.app .self (Eval.right .arg) ey)),hy⟩
    · exact ⟨_,.yes .arg (.yes (e.run (Eval.left .outer) (Eval.left .arg))
        (.mk (Eval.left .arg) .literal)),u,rfl,hu⟩

def searchNext : T := .app (.snd .outer) (.snd (.fst .outer))
def findSomeBody : T :=
  .branch .arg (.literal .nil)
    (.app (.lam (.branch .arg searchNext .arg)) (.app (.fst .outer) (.fst .arg)))

theorem list_findSome? (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => RO S)) (fun _ => Arrow (RL R) (fun _ => RO S)))
      (@List.findSome? α β) (.lam (.lam findSomeBody)) ρ := by
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro xs x hx
  induction xs generalizing x with
  | nil =>
    change x = .nil at hx
    subst x
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    obtain ⟨v,e,hv⟩ := hf a u hu
    rw [List.findSome?]
    cases he : f a <;> rw [he] at hv
    · change v = .nil at hv
      subst v
      obtain ⟨y,ey,hy⟩ := ih t ht
      exact ⟨y,.yes .arg (.app .lam (e.run (Eval.left .outer) (Eval.left .arg))
        (.no .arg (.app (Eval.right .outer) (Eval.right (Eval.left .outer)) ey))),hy⟩
    · obtain ⟨b,rfl,hb⟩ := hv
      exact ⟨_,.yes .arg (.app .lam (e.run (Eval.left .outer) (Eval.left .arg))
        (.yes .arg .arg)),b,rfl,hb⟩

def filterMapBody : T :=
  .branch .arg (.literal .nil)
    (.app (.lam (.branch .arg searchNext (.mk (.fst .arg) searchNext)))
      (.app (.fst .outer) (.fst .arg)))

theorem list_filterMap (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => RO S)) (fun _ => Arrow (RL R) (fun _ => RL S)))
      (@List.filterMap α β) (.lam (.lam filterMapBody)) ρ := by
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro xs x hx
  induction xs generalizing x with
  | nil =>
    change x = .nil at hx
    subst x
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    obtain ⟨v,e,hv⟩ := hf a u hu
    obtain ⟨y,ey,hy⟩ := ih t ht
    rw [List.filterMap]
    cases he : f a <;> rw [he] at hv
    · change v = .nil at hv
      subst v
      exact ⟨y,.yes .arg (.app .lam (e.run (Eval.left .outer) (Eval.left .arg))
        (.no .arg (.app (Eval.right .outer) (Eval.right (Eval.left .outer)) ey))),hy⟩
    · obtain ⟨b,rfl,hb⟩ := hv
      exact ⟨_,.yes .arg (.app .lam (e.run (Eval.left .outer) (Eval.left .arg))
        (.yes .arg (.mk (Eval.left .arg)
          (.app (Eval.right .outer) (Eval.right (Eval.left .outer)) ey)))),b,y,rfl,hb,hy⟩

def findIdxBody : T :=
  let xs := T.fst .arg
  let n := T.snd .arg
  .branch xs n (.branch (.app (.fst (.snd (.snd .outer))) (.fst xs))
    (.app .self (.mk (.snd xs) (.app succCode n))) n)

theorem findIdx_eval {R : Rel α} {f : α → Bool} {fn : T}
    (hf : Arrow R (fun _ => RB) f fn) {xs : List α} {x : T} (hx : RL R xs x)
    (n : ℕ) {z body : T} (cap : T) :
    Eval findIdxBody (.pair (.pair x (num n)) (.pair findIdxBody (.pair z (.pair body (.pair fn cap)))))
      (num (List.findIdx.go f xs n)) := by
  induction xs generalizing n x with
  | nil =>
    change x = .nil at hx
    subst x
    exact .no (Eval.left .arg) (Eval.right .arg)
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    obtain ⟨_,e,rfl⟩ := hf a u hu
    rw [List.findIdx.go]
    cases he : f a <;> rw [he] at e
    · exact .yes (Eval.left .arg) (.no (e.run (Eval.left (Eval.right (Eval.right .outer))) (Eval.left (Eval.left .arg)))
        (.app .self (.mk (Eval.right (Eval.left .arg)) (succ_eval (Eval.right .arg)))
          (ih ht (n+1))))
    · exact .yes (Eval.left .arg) (.yes (e.run (Eval.left (Eval.right (Eval.right .outer))) (Eval.left (Eval.left .arg)))
        (Eval.right .arg))

theorem list_findIdx (R : Rel α) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => RB)) (fun _ => Arrow (RL R) (fun _ => RN)))
      (@List.findIdx α) (.lam (.lam (.app (.lam findIdxBody) (.mk .arg (.literal (num 0)))))) ρ := by
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro xs x hx
  -- The looping closure captures the list argument. Use the preceding function frame.
  exact ⟨_,.app .lam (.mk .arg .literal) (findIdx_eval hf hx 0 _),rfl⟩

theorem list_findIdxGo (R : Rel α) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => RB)) (fun _ =>
      Arrow (RL R) (fun _ => Arrow RN (fun _ => RN))))
      (@List.findIdx.go α) (.lam (.lam (.lam (.app (.app (.lam (.app (.lam (.lam findIdxBody)) (.literal .nil))) (index 2))
        (.mk (.fst .outer) .arg))))) ρ := by
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  rintro n _ rfl
  exact ⟨_,.app (.app .lam (lookup_frame 2 fn rfl) (.app .lam .literal .lam)) (.mk (Eval.left .outer) .arg) (findIdx_eval hf hx n _),rfl⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.list_findIdx
