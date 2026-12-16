module

public import BitXBelow
public import SmallPart

@[expose] public section

/-! Constructors of the indexed SmallPart tree use a bounded tag and
the fields read by its recursor. Hidden natural indices are actual binary
data. The prime and lower-bound certificates never enter a node. -/
namespace BitXCode
set_option autoImplicit false
universe u
open SmallPart

def smallTree : {n : ℕ} → Tree n → T
  | _, .one => .nil
  | _, .prime p _ => .pair (.tag 0) (num p)
  | _, .exhausted a _ => .pair (.tag 1) (num a)
  | _, @Tree.split a b _ _ x y =>
    .pair (.tag 2) (.pair (.pair (num a) (smallTree x)) (.pair (num b) (smallTree y)))
  | _, @Tree.power a x k => .pair (.tag 3) (.pair (.pair (num a) (smallTree x)) (num k))

def RT (n : ℕ) : Rel (Tree n) := fun t v => v = smallTree t

def RTBelow {M : ∀ n, SmallPart.Tree n → Sort u} (Q : ∀ n t, Rel (M n t)) :
    (n : ℕ) → (t : Tree n) → Rel (@Tree.below M n t)
  | _, .one => Erased _
  | _, .prime _ _ => Erased _
  | _, .exhausted _ _ => Erased _
  | _, @Tree.split a b _ _ x y =>
    RPP (RPP (Q a x) (RTBelow Q a x)) (RPP (Q b y) (RTBelow Q b y))
  | _, @Tree.power a x _ => RPP (Q a x) (RTBelow Q a x)

theorem tree_one (ρ : T) : Realizes (RT 1) Tree.one (.literal .nil) ρ :=
  ⟨_,.literal,rfl⟩

theorem tree_prime (ρ : T) :
    Realizes (Arrow RN (fun p => Arrow (Erased (SmallPart.Prime p)) (fun _ => RT p)))
      Tree.prime (.lam (.lam (.mk (.literal (.tag 0)) (.fst .outer)))) ρ := by
  apply Realizes.lam
  rintro p _ rfl
  apply Realizes.lam
  intro _ _ _
  exact ⟨_,.mk .literal (Eval.left .outer),rfl⟩

theorem tree_exhausted (ρ : T) :
    Realizes (Arrow RN (fun a => Arrow (Erased (2 ≤ a)) (fun _ => RT a)))
      Tree.exhausted (.lam (.lam (.mk (.literal (.tag 1)) (.fst .outer)))) ρ := by
  apply Realizes.lam
  rintro p _ rfl
  apply Realizes.lam
  intro _ _ _
  exact ⟨_,.mk .literal (Eval.left .outer),rfl⟩

def splitTreeCode : T :=
  .lam (.lam (.lam (.lam (.lam (.lam (.mk (.literal (.tag 2))
    (.mk (.mk (index 5) (index 1)) (.mk (index 4) .arg))))))))

theorem tree_split (ρ : T) :
    Realizes (Arrow RN (fun a => Arrow RN (fun b =>
      Arrow (Erased (2 ≤ a)) (fun _ => Arrow (Erased (2 ≤ b)) (fun _ =>
        Arrow (RT a) (fun _ => Arrow (RT b) (fun _ => RT (a*b))))))))
      (@Tree.split) splitTreeCode ρ := by
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro b _ rfl
  apply Realizes.lam
  intro _ _ _
  apply Realizes.lam
  intro _ _ _
  apply Realizes.lam
  rintro x _ rfl
  apply Realizes.lam
  rintro y _ rfl
  exact ⟨_,.mk .literal (.mk (.mk (lookup_frame _ _ rfl) (lookup_frame _ _ rfl))
    (.mk (lookup_frame _ _ rfl) .arg)),rfl⟩

def powerTreeCode : T :=
  .lam (.lam (.lam (.mk (.literal (.tag 3)) (.mk (.mk (index 2) (index 1)) .arg))))

theorem tree_power (ρ : T) :
    Realizes (Arrow RN (fun a => Arrow (RT a) (fun _ => Arrow RN (fun k => RT (a^(k+1))))))
      (@Tree.power) powerTreeCode ρ := by
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro t _ rfl
  apply Realizes.lam
  rintro k _ rfl
  exact ⟨_,.mk .literal (.mk (.mk (lookup_frame _ _ rfl) (lookup_frame _ _ rfl)) .arg),rfl⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.tree_split
