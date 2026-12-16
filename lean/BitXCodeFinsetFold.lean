module

public import BitXCodeFinset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Fused traversal of the actual list of elements. The explicit binary
operation and neutral element are compiled in the caller's context. There
is no run-time algebraic structure, support enumeration or reordering. -/
namespace BitXCode
set_option autoImplicit false
universe u v

variable {α : Type u} {β : Type v}

def mapFoldBody : T :=
  let xs := T.fst .arg
  let rest := T.snd .arg
  let f := T.fst rest
  let op := T.fst (.snd rest)
  let z := T.snd (.snd rest)
  .branch xs z (.app (.app op (.app f (.fst xs))) (.app .self (.mk (.snd xs) rest)))

private theorem mapFoldEval {R : Rel α} {S : Rel β} {f : α → β} {op : β → β → β}
    {z : β} {xs : List α} {lst fn bin zero : T} (cap : T)
    (hf : Arrow R (fun _ => S) f fn) (hop : Arrow S (fun _ => Arrow S (fun _ => S)) op bin)
    (hz : S z zero) (hl : RL R xs lst) :
    ∃ out, Eval mapFoldBody
        (.pair (.pair lst (.pair fn (.pair bin zero))) (.pair mapFoldBody cap)) out ∧
      S ((xs.map f).foldr op z) out := by
  induction xs generalizing lst with
  | nil =>
    change lst = .nil at hl
    subst lst
    exact ⟨zero,.no (Eval.left .arg) (Eval.right (Eval.right (Eval.right .arg))),hz⟩
  | cons a xs ih =>
    obtain ⟨x,t,rfl,ha,ht⟩ := hl
    obtain ⟨y,ey,hy⟩ := hf a x ha
    obtain ⟨v,ev,hv⟩ := hop (f a) y hy
    obtain ⟨u,eu,hu⟩ := ih ht
    obtain ⟨w,ew,hw⟩ := hv _ u hu
    exact ⟨w,.yes (Eval.left .arg)
      (ew.run (ev.run (Eval.left (Eval.right (Eval.right .arg)))
        (ey.run (Eval.left (Eval.right .arg)) (Eval.left (Eval.left .arg))))
        (.app .self (.mk (Eval.right (Eval.left .arg)) (Eval.right .arg)) eu)),hw⟩

def foldCode : T := .lam (.lam (.lam (.lam (.lam (.lam
  (.app (.lam mapFoldBody) (.mk .arg (.mk (index 1) (.mk (index 5) (index 2))))))))))

theorem finset_fold (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (Arrow S (fun _ => Arrow S (fun _ => S))) (fun op =>
      Arrow (Erased (Std.Commutative op)) (fun _ =>
      Arrow (Erased (Std.Associative op)) (fun _ => Arrow S (fun _ =>
      Arrow (Arrow R (fun _ => S)) (fun _ => Arrow (RFinset R) (fun _ => S)))))))
      (@Finset.fold α β) foldCode ρ := by
  apply Realizes.lam
  intro op bin hop
  apply Realizes.lam
  intro _ _ _
  apply Realizes.lam
  intro _ _ _
  apply Realizes.lam
  intro z zero hz
  apply Realizes.lam
  intro f fn hf
  apply Realizes.lam
  rintro ⟨_,hn⟩ t ⟨xs,e,ht⟩
  simp only [] at e
  subst_vars
  obtain ⟨v,ev,hv⟩ := mapFoldEval _ hf hop hz ht
  exact ⟨v,.app .lam (.mk .arg (.mk (lookup_frame _ _ rfl)
    (.mk (lookup_frame _ _ rfl) (lookup_frame _ _ rfl)))) ev,hv⟩

def setFoldCode : T := .lam (.lam (.lam (.lam
  (.app (.lam mapFoldBody) (.mk (index 1) (.mk .arg (.mk (index 3) (index 2))))))))

private theorem setFold (R : Rel α) (S : Rel β) (ρ : T) {op : β → β → β} {z : β}
    {binCode initial : T}
    (hop : Realizes (Arrow S (fun _ => Arrow S (fun _ => S))) op binCode ρ)
    (hz : Realizes S z initial ρ) (F : Finset α → (α → β) → β)
    (law : ∀ (xs : List α) (h : (Multiset.ofList xs).Nodup) (f : α → β),
      F ⟨Multiset.ofList xs,h⟩ f = (xs.map f).foldr op z) :
    Realizes (Arrow (RFinset R) (fun _ => Arrow (Arrow R (fun _ => S)) (fun _ => S)))
      F (.app (.app setFoldCode binCode) initial) ρ := by
  obtain ⟨bin,eb,hb⟩ := hop
  obtain ⟨zero,ez,hz⟩ := hz
  let tail := T.app (.lam mapFoldBody) (.mk (index 1) (.mk .arg (.mk (index 3) (index 2))))
  let frame₁ := T.pair bin (.pair (.lam (.lam (.lam tail))) ρ)
  let frame₂ := T.pair zero (.pair (.lam (.lam tail)) frame₁)
  refine ⟨.pair (.lam tail) frame₂,.app (.app .lam eb .lam) ez .lam,?_⟩
  rintro ⟨_,hn⟩ t ⟨xs,e,ht⟩
  simp only [] at e
  subst_vars
  let cap := T.pair t (.pair (.lam tail) frame₂)
  refine ⟨.pair tail cap,⟨_,_,rfl,.lam⟩,?_⟩
  intro f fn hf
  obtain ⟨v,ev,hv⟩ := mapFoldEval (.pair fn (.pair tail cap)) hf hb hz ht
  refine ⟨v,⟨_,_,rfl,.app .lam (.mk (lookup_frame _ _ rfl)
    (.mk .arg (.mk (lookup_frame _ _ rfl) (lookup_frame _ _ rfl)))) ev⟩,?_⟩
  rw [← law xs hn f] at hv
  exact hv

theorem finset_sum [AddCommMonoid β] (R : Rel α) (S : Rel β) (ρ : T) {c d : T}
    (hop : Realizes (Arrow S (fun _ => Arrow S (fun _ => S))) (· + ·) c ρ)
    (hz : Realizes S 0 d ρ) :
    Realizes (Arrow (RFinset R) (fun _ => Arrow (Arrow R (fun _ => S)) (fun _ => S)))
      (@Finset.sum α β _) (.app (.app setFoldCode c) d) ρ :=
  setFold R S ρ hop hz _ (fun _ _ _ => rfl)

theorem finset_prod [CommMonoid β] (R : Rel α) (S : Rel β) (ρ : T) {c d : T}
    (hop : Realizes (Arrow S (fun _ => Arrow S (fun _ => S))) (· * ·) c ρ)
    (hz : Realizes S 1 d ρ) :
    Realizes (Arrow (RFinset R) (fun _ => Arrow (Arrow R (fun _ => S)) (fun _ => S)))
      (@Finset.prod α β _) (.app (.app setFoldCode c) d) ρ :=
  setFold R S ρ hop hz _ (fun _ _ _ => rfl)

theorem finset_sup [SemilatticeSup β] [OrderBot β] (R : Rel α) (S : Rel β) (ρ : T) {c d : T}
    (hop : Realizes (Arrow S (fun _ => Arrow S (fun _ => S))) (· ⊔ ·) c ρ)
    (hz : Realizes S ⊥ d ρ) :
    Realizes (Arrow (RFinset R) (fun _ => Arrow (Arrow R (fun _ => S)) (fun _ => S)))
      (@Finset.sup β α _ _) (.app (.app setFoldCode c) d) ρ :=
  setFold R S ρ hop hz _ (fun _ _ _ => rfl)

theorem finset_gcd [CommMonoidWithZero β] [NormalizedGCDMonoid β]
    (R : Rel α) (S : Rel β) (ρ : T) {c d : T}
    (hop : Realizes (Arrow S (fun _ => Arrow S (fun _ => S))) GCDMonoid.gcd c ρ)
    (hz : Realizes S 0 d ρ) :
    Realizes (Arrow (RFinset R) (fun _ => Arrow (Arrow R (fun _ => S)) (fun _ => S)))
      (@Finset.gcd β α _ _) (.app (.app setFoldCode c) d) ρ :=
  setFold R S ρ hop hz _ (fun _ _ _ => rfl)

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.finset_sup
