module

public import BitXData

@[expose] public section

namespace BitXCode
universe u

def finCaseCode : T :=
  .lam (.lam (.lam (.branch .arg (index 2) (.app (index 1) (.app predCode .arg)))))

theorem fin_cases (n : ℕ) {M : Fin (n+1) → Sort u} (R : ∀ a, Rel (M a)) (ρ : T) :
    Realizes (Arrow (R 0) (fun _ => Arrow (Arrow (RF n) (fun i => R i.succ))
      (fun _ => Arrow (RF (n+1)) R))) (@Fin.cases n M) finCaseCode ρ := by
  apply Realizes.lam
  intro z zv hz
  apply Realizes.lam
  intro f fv hf
  apply Realizes.lam
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro t h
    change t = num 0 at h
    rw [num_zero] at h
    subst t
    exact ⟨_,.no .arg (lookup_frame _ _ rfl),hz⟩
  · intro t h
    change t = num (j.val+1) at h
    subst t
    obtain ⟨v,hv,q⟩ := hf j (num j.val) rfl
    refine ⟨v,?_,q⟩
    refine Eval.yes (c := .arg) (a := .bit (decide ((j.val+1)%2=1)))
      (b := num ((j.val+1)/2)) ?_ (hv.run (lookup_frame _ _ rfl) (pred_eval (n := j.val+1) .arg))
    rw [← num_pos (by omega : 0 < j.val+1)]
    exact .arg

theorem fin_empty {α : Sort u} (R : Rel α) (ρ : T) :
    Realizes (Arrow (RF 0) (fun _ => R)) (@Fin.elim0 α) (.lam .arg) ρ := by
  apply Realizes.lam
  intro i
  exact Fin.elim0 i
end BitXCode
#check @Fin.elim0
#check @BitXCode.num_pos
