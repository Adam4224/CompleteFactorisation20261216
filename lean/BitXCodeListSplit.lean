module

public import BitXCodeFinsetFilter

@[expose] public section

/-! The split routine walks the requested prefix once, sharing the
untouched suffix. A single binding retains both results of the recursive
call. The sort routine uses this for contiguous halves. -/
namespace BitXCode
set_option autoImplicit false
universe u
variable {α : Type u}

def splitListBody : T :=
  let n := T.fst .arg
  let xs := T.snd .arg
  let stop := T.mk (.literal .nil) xs
  let rest := T.app .self (.mk (.app predCode n) (.snd xs))
  let bind := T.lam (.mk (.mk (.fst (.snd (.fst .outer))) (.fst .arg)) (.snd .arg))
  .branch n stop (.branch xs stop (.app bind rest))

theorem splitList_eval {R : Rel α} {xs : List α} {x : T}
    (r : RL R xs x) (n : ℕ) (cap : T) :
    ∃ a b, Eval splitListBody (.pair (.pair (num n) x) (.pair splitListBody cap)) (.pair a b) ∧
      RL R (xs.take n) a ∧ RL R (xs.drop n) b := by
  induction n generalizing xs x with
  | zero =>
    rw [num_zero]
    exact ⟨_,_,.no (Eval.left .arg) (.mk .literal (Eval.right .arg)),rfl,r⟩
  | succ n ih =>
    have pos := Nat.succ_pos n
    cases xs with
    | nil =>
      change x = .nil at r
      subst x
      exact ⟨_,_,Eval.positive (Eval.left .arg) pos (.no (Eval.right .arg)
        (.mk .literal (Eval.right .arg))),rfl,rfl⟩
    | cons y ys =>
      obtain ⟨v,w,rfl,hv,hw⟩ := r
      obtain ⟨a,b,ev,ha,hb⟩ := ih hw
      have dec {c : T} : Eval (.app predCode (.fst .arg))
          (.pair (.pair (num (n+1)) (.pair v w)) c) (num n) := by
        simpa only [Nat.add_sub_cancel] using
          pred_eval (Eval.left (Eval.arg (x:=.pair (num (n+1)) (.pair v w)) (f:=c)))
      rw [List.take_succ_cons,List.drop_succ_cons]
      exact ⟨_,_,Eval.positive (Eval.left .arg) pos (.yes (Eval.right .arg)
        (.app .lam (.app .self (.mk dec (Eval.right (Eval.right .arg))) ev)
          (.mk (.mk (Eval.left (Eval.right (Eval.left .outer))) (Eval.left .arg)) (Eval.right .arg)))),
        ⟨v,a,rfl,hv,ha⟩,hb⟩

def splitListCall : T := .app (.lam splitListBody) (.mk (.fst .outer) .arg)

theorem list_splitAt (R : Rel α) (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow (RL R) (fun _ => RP (RL R) (RL R))))
      (@List.splitAt α) (.lam (.lam splitListCall)) ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro xs x r
  obtain ⟨a,b,ev,ha,hb⟩ := splitList_eval r n _
  rw [List.splitAt_eq]
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) ev,a,b,rfl,ha,hb⟩

theorem list_take (R : Rel α) (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow (RL R) (fun _ => RL R)))
      (@List.take α) (.lam (.lam (.fst splitListCall))) ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro xs x r
  obtain ⟨a,b,ev,ha,hb⟩ := splitList_eval r n _
  exact ⟨a,Eval.left (.app .lam (.mk (Eval.left .outer) .arg) ev),ha⟩

theorem list_drop (R : Rel α) (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow (RL R) (fun _ => RL R)))
      (@List.drop α) (.lam (.lam (.snd splitListCall))) ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro xs x r
  obtain ⟨a,b,ev,ha,hb⟩ := splitList_eval r n _
  exact ⟨b,Eval.right (.app .lam (.mk (Eval.left .outer) .arg) ev),hb⟩

theorem list_length (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => RN)) (@List.length α) (.lam sizeOfListBody) ρ := by
  apply Realizes.lam
  intro xs x r
  exact ⟨_,sizeOfList_eval _ r,rfl⟩

end BitXCode
