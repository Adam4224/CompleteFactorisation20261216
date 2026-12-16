module

public import BitXCodeListSplit
import all Init.Data.List.Sort.Basic

@[expose] public section

/-!
Stable merge sort. The left element wins a true comparison and the split
is contiguous, with the odd element on the left. All equations are proved
without any law on the supplied comparator. The split and each recursive
sort are evaluated exactly once. The recursive measure is proof-only.
-/
namespace BitXCode
set_option autoImplicit false
universe u
variable {α : Type u}

abbrev RCompare (R : Rel α) := Arrow R (fun _ => Arrow R (fun _ => RB))

def mergeListBody : T :=
  let xs := T.fst .arg
  let ys := T.fst (.snd .arg)
  let cmp := T.snd (.snd .arg)
  let test := T.app (.app cmp (.fst xs)) (.fst ys)
  let left := T.mk (.fst xs) (.app .self (.mk (.snd xs) (.snd .arg)))
  let right := T.mk (.fst ys) (.app .self (.mk xs (.mk (.snd ys) cmp)))
  .branch xs ys (.branch ys xs (.branch test right left))

theorem mergeList_eval {R : Rel α} {le : α → α → Bool} {cmp : T} (h : RCompare R le cmp)
    {xs ys : List α} {x y : T} (hx : RL R xs x) (hy : RL R ys y) (cap : T) :
    ∃ z, Eval mergeListBody (.pair (.pair x (.pair y cmp)) (.pair mergeListBody cap)) z ∧
      RL R (xs.merge ys le) z := by
  match xs with
  | [] =>
    change x = .nil at hx
    subst x
    rw [List.nil_merge]
    exact ⟨y,.no (Eval.left .arg) (Eval.left (Eval.right .arg)),hy⟩
  | a :: xs =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    match ys with
    | [] =>
      change y = .nil at hy
      subst y
      rw [List.merge_right]
      exact ⟨_,.yes (Eval.left .arg) (.no (Eval.left (Eval.right .arg)) (Eval.left .arg)),
        _,_,rfl,hu,ht⟩
    | b :: ys =>
      obtain ⟨v,r,rfl,hv,hr⟩ := hy
      obtain ⟨f,ef,hf⟩ := h a u hu
      obtain ⟨_,eb,rfl⟩ := hf b v hv
      rw [List.merge]
      cases e : le a b <;> rw [e] at eb
      · obtain ⟨w,ew,hw⟩ := mergeList_eval h
          (xs := a::xs) (x := .pair u t) ⟨u,t,rfl,hu,ht⟩ hr cap
        exact ⟨_,.yes (Eval.left .arg) (.yes (Eval.left (Eval.right .arg))
          (.no (eb.run (ef.run (Eval.right (Eval.right .arg)) (Eval.left (Eval.left .arg)))
            (Eval.left (Eval.left (Eval.right .arg))))
            (.mk (Eval.left (Eval.left (Eval.right .arg)))
              (.app .self (.mk (Eval.left .arg) (.mk (Eval.right (Eval.left (Eval.right .arg)))
                (Eval.right (Eval.right .arg)))) ew)))),v,w,rfl,hv,hw⟩
      · obtain ⟨w,ew,hw⟩ := mergeList_eval h ht
          (ys := b::ys) (y := .pair v r) ⟨v,r,rfl,hv,hr⟩ cap
        exact ⟨_,.yes (Eval.left .arg) (.yes (Eval.left (Eval.right .arg))
          (.yes (eb.run (ef.run (Eval.right (Eval.right .arg)) (Eval.left (Eval.left .arg)))
            (Eval.left (Eval.left (Eval.right .arg))))
            (.mk (Eval.left (Eval.left .arg))
              (.app .self (.mk (Eval.right (Eval.left .arg)) (Eval.right .arg)) ew)))),
          u,w,rfl,hu,hw⟩
termination_by xs.length + ys.length
decreasing_by all_goals simp only [List.length_cons]; omega

def mergeListCode : T :=
  .lam (.lam (.lam (.app (.lam mergeListBody) (.mk (index 2) (.mk (index 1) .arg)))))

theorem list_merge (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => Arrow (RL R) (fun _ =>
      Arrow (RCompare R) (fun _ => RL R)))) (@List.merge α) mergeListCode ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  intro ys y hy
  apply Realizes.lam
  intro le cmp h
  obtain ⟨z,ez,hz⟩ := mergeList_eval h hx hy _
  exact ⟨z,.app .lam (.mk (lookup_frame 2 x rfl) (.mk (lookup_frame 1 y rfl) .arg)) ez,hz⟩

def sortCombine : T :=
  let recurse := T.snd .outer
  let cmp := T.snd (.fst .outer)
  let left := T.app recurse (.mk (.fst .arg) cmp)
  let right := T.app recurse (.mk (.snd .arg) cmp)
  .app (.lam mergeListBody) (.mk left (.mk right cmp))

def sortListBody : T :=
  let xs := T.fst .arg
  let mid := T.snd (.app succCode (.app (.lam sizeOfListBody) xs))
  let split := T.app (.lam splitListBody) (.mk mid xs)
  .branch xs xs (.branch (.snd xs) xs (.app (.lam sortCombine) split))

abbrev SortFrame (x cmp cap : T) := T.pair (.pair x cmp) (.pair sortListBody cap)

theorem sortList_eval {R : Rel α} {le : α → α → Bool} {cmp : T} (h : RCompare R le cmp)
    {xs : List α} {x : T} (hx : RL R xs x) (cap : T) :
    ∃ z, Eval sortListBody (SortFrame x cmp cap) z ∧ RL R (xs.mergeSort le) z := by
  match xs with
  | [] =>
    change x = .nil at hx
    subst x
    rw [List.mergeSort]
    exact ⟨_,.no (Eval.left .arg) (Eval.left .arg),rfl⟩
  | [a] =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hx
    change t = .nil at ht
    subst t
    rw [List.mergeSort]
    exact ⟨_,.yes (Eval.left .arg) (.no (Eval.right (Eval.left .arg)) (Eval.left .arg)),
      _,_,rfl,hu,rfl⟩
  | a :: b :: xs =>
    let n := (a::b::xs).length
    let mid := (n+1)/2
    obtain ⟨u,_,rfl,hu,t⟩ := hx
    obtain ⟨v,r,rfl,hv,hr⟩ := t
    let x := T.pair u (.pair v r)
    have rep : RL R (a::b::xs) x := ⟨_,_,rfl,hu,_,_,rfl,hv,hr⟩
    let env := SortFrame x cmp cap
    obtain ⟨left,right,split,hl,hr'⟩ := splitList_eval rep mid env
    obtain ⟨l,el,rl⟩ := sortList_eval h hl cap
    obtain ⟨q,eq,rq⟩ := sortList_eval h hr' cap
    obtain ⟨z,ez,rz⟩ := mergeList_eval h rl rq (.pair (.pair left right) (.pair sortCombine env))
    have len : Eval (.app (.lam sizeOfListBody) (.fst .arg)) env (num n) :=
      .app .lam (Eval.left .arg) (sizeOfList_eval env rep)
    have cut : Eval (.snd (.app succCode (.app (.lam sizeOfListBody) (.fst .arg)))) env
        (num mid) := (succ_eval len).half
    refine ⟨z,.yes (Eval.left .arg) (.yes (Eval.right (Eval.left .arg))
      (.app .lam (.app .lam (.mk cut (Eval.left .arg)) split)
        (.app .lam (.mk (.app (Eval.right .outer) (.mk (Eval.left .arg)
            (Eval.right (Eval.left .outer))) el)
          (.mk (.app (Eval.right .outer) (.mk (Eval.right .arg)
            (Eval.right (Eval.left .outer))) eq) (Eval.right (Eval.left .outer)))) ez))),?_⟩
    rw [List.mergeSort]
    simpa only [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
      using rz
termination_by xs.length
decreasing_by all_goals simp; omega

def sortListCode : T := .lam (.lam (.app (.lam sortListBody) (.mk (.fst .outer) .arg)))

theorem list_mergeSort (R : Rel α) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => Arrow (RCompare R) (fun _ => RL R)))
      (@List.mergeSort α) sortListCode ρ := by
  apply Realizes.lam
  intro xs x hx
  apply Realizes.lam
  intro le cmp h
  obtain ⟨z,ez,hz⟩ := sortList_eval h hx _
  exact ⟨z,.app .lam (.mk (Eval.left .outer) .arg) ez,hz⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.list_mergeSort
