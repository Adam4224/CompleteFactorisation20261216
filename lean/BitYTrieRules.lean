module

public import BitYTrieOps

@[expose] public section

/-! Curried tree-code rules for arrays. The body calls below run on
evaluated arguments, so each argument computation is shared. -/
namespace BitYTrie
open BitXCode BitXHeap.Tree
universe u
variable {α : Type u}

def getCode : T := .lam (.lam (.app (.lam getBody) (.mk (index 1) .arg)))
def getElemCode : T :=
  .lam (.lam (.lam (.fst (.app (.lam getBody) (.mk (index 2) (index 1))))))
def getDCode : T :=
  .lam (.lam (.lam (.app (.lam (.branch .arg (index 1) (.fst .arg)))
    (.app (.lam getBody) (.mk (index 2) (index 1))))))
def setCode : T :=
  .lam (.lam (.lam (.lam (.app (.lam setBody) (.mk (index 3) (.mk (index 2) (index 1)))))))
def pushCode : T := .lam (.lam (.app (.lam pushBody) (.mk (index 1) .arg)))

theorem array_empty (R : Rel α) (ρ : T) :
    Realizes (RA R) (@Array.empty α) (.literal empty) ρ :=
  ⟨_,.literal,ra_empty R⟩

theorem array_emptyWithCapacity (R : Rel α) (ρ : T) :
    Realizes (Arrow RN (fun _ => RA R)) (@Array.emptyWithCapacity α) (.lam (.literal empty)) ρ :=
  Realizes.lam (fun _ _ _ => ⟨_,.literal,ra_empty R⟩)

theorem array_size (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun _ => RN)) (@Array.size α) (.lam (.fst .arg)) ρ :=
  Realizes.lam (fun _ _ h => ⟨_,.fst .arg,h.size⟩)

theorem array_getElem? (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun _ => Arrow RN (fun _ => RO R)))
      (fun (a : Array α) (i : ℕ) => a[i]?) getCode ρ := by
  apply Realizes.lam
  intro a x hx
  apply Realizes.lam
  rintro i _ rfl
  exact ⟨_,.app .lam (.mk (lookup_frame 1 x rfl) .arg) (get_counted x i _).value,hx.get? i⟩

theorem array_getElem (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun a => Arrow RN (fun i =>
      Arrow (Erased (i < a.size)) (fun _ => R))))
      (fun (a : Array α) (i : ℕ) (h : i < a.size) => a[i]) getElemCode ρ := by
  apply Realizes.lam
  intro a x hx
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro h _ _
  exact ⟨_,.fst (.app .lam (.mk (lookup_frame 2 x rfl) (lookup_frame 1 (num i) rfl))
    (get_counted x i _).value),hx.get h⟩

theorem array_getInternal (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun a => Arrow RN (fun i =>
      Arrow (Erased (i < a.size)) (fun _ => R))))
      (@Array.getInternal α) getElemCode ρ := array_getElem R ρ

theorem array_getD (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun _ => Arrow RN (fun _ => Arrow R (fun _ => R))))
      (@Array.getD α) getDCode ρ := by
  apply Realizes.lam
  intro a x hx
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro b v hv
  have hr := hx.get? i
  unfold Array.getD
  by_cases h : i < a.size
  · rw [Array.getElem?_eq_getElem h] at hr
    obtain ⟨y,eq,hy⟩ := hr
    rw [dite_eq_left h]
    refine ⟨y,.app .lam (.app .lam (.mk (lookup_frame 2 x rfl) (lookup_frame 1 (num i) rfl))
      (get_counted x i _).value) ?_,hy⟩
    rw [eq]
    exact .yes .arg (Eval.left .arg)
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at hr
    change read x.right i = .nil at hr
    rw [dite_eq_right h]
    refine ⟨v,.app .lam (.app .lam (.mk (lookup_frame 2 x rfl) (lookup_frame 1 (num i) rfl))
      (get_counted x i _).value) ?_,hv⟩
    rw [hr]
    exact .no .arg (lookup_frame 1 v rfl)

theorem array_set (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun a => Arrow RN (fun i => Arrow R (fun _ =>
      Arrow (Erased (i < a.size)) (fun _ => RA R)))))
      (@Array.set α) setCode ρ := by
  apply Realizes.lam
  intro a x hx
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro b v hv
  apply Realizes.lam
  intro hi _ _
  exact ⟨_,.app .lam (.mk (lookup_frame 3 x rfl) (.mk (lookup_frame 2 (num i) rfl)
    (lookup_frame 1 v rfl))) (set_counted x i v _).value,hx.set hi hv⟩

theorem array_push (R : Rel α) (ρ : T) :
    Realizes (Arrow (RA R) (fun _ => Arrow R (fun _ => RA R)))
      (@Array.push α) pushCode ρ := by
  apply Realizes.lam
  intro a x hx
  apply Realizes.lam
  intro b v hv
  obtain ⟨_,_,e⟩ := push_counted x a.size v _ hx.size
  exact ⟨_,.app .lam (.mk (lookup_frame 1 x rfl) .arg) e.value,hx.push hv⟩

end BitYTrie

set_option linter.hashCommand false in
#print axioms BitYTrie.array_push
set_option linter.hashCommand false in
#print axioms BitYTrie.array_set
