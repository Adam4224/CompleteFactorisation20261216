module

public import BitYProbeCountTabulate
public import BitYProbeCountTape

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYCost
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
variable {S : Type} {e : S → T} {w n : S → ℕ}

def maybe {α : Type} (enc : α → T) : Option α → T
  | none => .nil
  | some a => .pair (enc a) .nil

def firstSome : T → T → T
  | .nil,z => z
  | .pair x y,_ => .pair x y

def consSome : T → T → T
  | .pair x _,.pair y _ => .pair (.pair x y) .nil
  | _,_ => .nil

theorem someFirst {a b : S → T} (h : Fast e w a) (j : Fast e w b) :
    Fast e w (fun s => firstSome (a s) (b s)) := by
  obtain ⟨p,_,hp,h⟩ := h
  obtain ⟨q,_,hq,j⟩ := j
  refine ⟨.branch p q p,_,((hp.add hp).add hq).add (.const 1),?_⟩
  intro s c
  dsimp only
  have t := h s c
  cases ha : a s with
  | nil =>
    rw [ha] at t
    exact (Within.no t (j s c)).mono (by omega)
  | pair x y =>
    rw [ha] at t
    exact (Within.yes t t).mono (by omega)

theorem someCons {a b : S → T} (h : Fast e w a) (j : Fast e w b) :
    Fast e w (fun s => consSome (a s) (b s)) := by
  obtain ⟨p,_,hp,h⟩ := h
  obtain ⟨q,_,hq,j⟩ := j
  refine ⟨.branch p (.literal .nil) (.branch q (.literal .nil)
    (.mk (.mk (.fst p) (.fst q)) (.literal .nil))),_,
    (((hp.add hp).add hq).add hq).add (.const 10),?_⟩
  intro s c
  dsimp only
  have t := h s c
  have u := j s c
  cases ha : a s with
  | nil =>
    rw [ha] at t
    exact (Within.no t Within.literal).mono (by omega)
  | pair x y =>
    rw [ha] at t
    cases hb : b s with
    | nil =>
      rw [hb] at u
      exact (Within.yes t (Within.no u Within.literal)).mono (by omega)
    | pair z v =>
      rw [hb] at u
      exact (Within.yes t (Within.yes u ((t.left.mk u.left).mk Within.literal))).mono (by omega)

theorem foldRows (v : ∀ s, Fin (n s) → T) (count : Num e w n) (len : Small w n)
    (get : Fast (rowIn e n) (fun u => w u.1) (fun u => v u.1 u.2))
    (op : T → T → T) (init : T)
    (step : ∀ {U : Type} {y : U → T} {c : U → ℕ} {a b : U → T},
      Fast y c a → Fast y c b → Fast y c (fun s => op (a s) (b s))) :
    Fast e w (fun s => (List.ofFn (v s)).foldr op init) := by
  let r := fun s i => ((List.ofFn (v s)).drop i).foldr op init
  apply suffixFold r count len
  · have eq : (fun s => r s (n s)) = (fun _ : S => init) := by
      funext s
      dsimp only [r]
      rw [List.drop_eq_nil_of_le (show (List.ofFn (v s)).length ≤ n s by simp)]
      rfl
    rw [eq]
    exact Fast.const _
  · have src : Fast (suffixIn e n r) (fun u => w u.1)
        (fun u => .pair (e u.1) (.pair (num u.2.val) (r u.1 (u.2.val+1)))) := .input
    have head := Fast.bind id (src.left.pair src.right.left) get
    have eq : (fun u : Index n => r u.1 u.2.val) =
        (fun u : Index n => op (v u.1 u.2) (r u.1 (u.2.val+1))) := by
      funext u
      dsimp only [r]
      rw [List.drop_eq_getElem_cons (show u.2.val < (List.ofFn (v u.1)).length by simp),
        List.getElem_ofFn]
      rfl
    rw [eq]
    exact step head src.right.right

theorem first_eq {α β : Type} (enc : β → T) (trial : α → Option β)
    (m : ℕ) (t : Fin m → α) :
    maybe enc (NativeProbeFirstSuccess.run trial m t) =
      (List.ofFn fun i => maybe enc (trial (t i))).foldr firstSome .nil := by
  induction m with
  | zero => rw [NativeProbeFirstSuccess.run,List.ofFn_zero]; rfl
  | succ m ih =>
    rw [NativeProbeFirstSuccess.run,List.ofFn_succ,List.foldr_cons]
    cases h : trial (t 0) with
    | none => exact ih (fun j => t j.succ)
    | some v => rfl

theorem seq_eq {α : Type} (enc : α → T) (m : ℕ) (t : Fin m → Option α) :
    maybe (fun f : Fin m → α => tab (fun i => enc (f i)))
        (NativeProbeOrderedAssembly.seq m (S:=fun _ => α) t) =
      (List.ofFn fun i => maybe enc (t i)).foldr consSome (.pair .nil .nil) := by
  induction m with
  | zero =>
    simp only [NativeProbeOrderedAssembly.seq,maybe,tab,List.ofFn_zero]
    rfl
  | succ m ih =>
    rw [NativeProbeOrderedAssembly.seq,List.ofFn_succ,List.foldr_cons,← ih (fun j => t j.succ)]
    cases h : t 0 with
    | none => rfl
    | some x =>
      cases hz : NativeProbeOrderedAssembly.seq m (S:=fun _ => α) (fun j => t j.succ) with
      | none => rfl
      | some f =>
        simp only [maybe,tab,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ]
        rfl

end BitYProbeCount
#print axioms BitYProbeCount.seq_eq
