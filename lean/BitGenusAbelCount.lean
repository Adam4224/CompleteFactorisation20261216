module

public import BitGenusDoubleCover

@[expose] public section

/-! Count effective rational divisors of degree two using the Abel map.
The canonical class has a full pencil. Every other class has a unique
effective divisor, represented by a pair up to transposition. -/
noncomputable section
namespace BitGenusAbelCount
open BitGenusDoubleCover
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

variable {X A : Type} {i F : X → X} {G : A → A}

def pairF (F : X → X) (z : X × X) := (F z.1,F z.2)

def split (F : X → X) : Fix (pairF F) ≃ Fix F × Fix F where
  toFun z := (⟨z.1.1,congrArg Prod.fst z.2⟩,⟨z.1.2,congrArg Prod.snd z.2⟩)
  invFun z := ⟨(z.1.1,z.2.1),Prod.ext z.1.2 z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def nonsplit (F : X → X) : Anti (pairF F) Prod.swap ≃ Fix (F ∘ F) where
  toFun z := ⟨z.1.1,(congrArg F (congrArg Prod.fst z.2)).trans (congrArg Prod.snd z.2)⟩
  invFun z := ⟨(z.1,F z.1),Prod.ext rfl z.2⟩
  left_inv z := Subtype.ext (Prod.ext rfl (congrArg Prod.fst z.2))
  right_inv _ := rfl

structure Abel (i : X → X) (A : Type) where
  origin : A
  d : X × X → A
  onto : Function.Surjective d
  symm : ∀ z, d z.swap = d z
  canonical : ∀ z, d z = origin ↔ z.2 = i z.1
  unique : ∀ x z, d x ≠ origin → d z = d x → z = x ∨ z = x.swap

abbrev Pairs (F : X → X) := Code (pairF F) Prod.swap

def pencil (D : Abel i A) (inv : Function.Involutive i) (comm : ∀ x, F (i x) = i (F x)) :
    Code F i ≃ {c : Pairs F // D.d (point c) = D.origin} where
  toFun
    | .inl x => ⟨Sum.inl ⟨(x.val,i x.val),Prod.ext x.2 ((comm x.val).trans
        (congrArg i x.2))⟩,(D.canonical _).mpr rfl⟩
    | .inr x => ⟨Sum.inr ⟨(x.val,i x.val),Prod.ext x.2 ((comm x.val).trans
        ((congrArg i x.2).trans (inv x.val)))⟩,(D.canonical _).mpr rfl⟩
  invFun
    | ⟨.inl z,_⟩ => .inl ⟨z.val.1,congrArg Prod.fst z.2⟩
    | ⟨.inr z,h⟩ => .inr ⟨z.val.1,(congrArg Prod.fst z.2).trans ((D.canonical z.val).mp h)⟩
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by
    rintro ⟨(z|z),h⟩
    · exact Subtype.ext (congrArg Sum.inl (Subtype.ext
        (Prod.ext rfl ((D.canonical z.val).mp h).symm)))
    · exact Subtype.ext (congrArg Sum.inr (Subtype.ext
        (Prod.ext rfl ((D.canonical z.val).mp h).symm)))

theorem count (D : Abel i A) (inv : Function.Involutive i)
    (comm : ∀ x, F (i x) = i (F x)) (acts : ∀ z, D.d (pairF F z) = G (D.d z))
    (zero : G D.origin = D.origin) [Finite (Fix F)] [Finite (Fix (F ∘ F))]
    [Finite (Anti F i)] [Finite (Fix G)] :
    Nat.card (Fix F)^2 + Nat.card (Fix (F ∘ F)) + 2 =
      2 * Nat.card (Fix G) + (Nat.card (Fix F) + Nat.card (Anti F i)) := by
  let _ := Fintype.ofFinite (Fix G)
  let : Finite (Fix (pairF F)) := Finite.of_equiv _ (split F).symm
  let : Finite (Anti (pairF F) Prod.swap) := Finite.of_equiv _ (nonsplit F).symm
  let f : Pairs F → Fix G := project D.d D.symm acts
  let o : Fix G := ⟨D.origin,zero⟩
  have special : Nat.card {c // f c = o} = Nat.card (Fix F) + Nat.card (Anti F i) := by
    have eq : (fun c => f c = o) = (fun c => D.d (point c) = D.origin) := by
      funext c
      exact propext Subtype.ext_iff
    rw [eq,← Nat.card_congr (pencil D inv comm),Nat.card_sum]
  have fibers (y : Fix G) : Nat.card {c // f c = y} + (if y = o then 2 else 0) =
      2 + (if y = o then Nat.card (Fix F) + Nat.card (Anti F i) else 0) := by
    by_cases eq : y = o
    · rw [eq,special]
      simp [add_comm]
    · have reg : Nat.card {c // f c = y} = 2 :=
        regular (F := pairF F) (i := Prod.swap) (G := G) (fun _ => rfl) (fun _ => rfl) D.d D.symm acts D.onto y
          (fun x hx z hz => D.unique x z (fun e => eq (Subtype.ext (hx.symm.trans e)))
            (hz.trans hx.symm))
      simp [eq,reg]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => fibers y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← total f] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_eq_left,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at h
  rw [Nat.card_sum,Nat.card_congr (split F),Nat.card_prod,Nat.card_congr (nonsplit F)] at h
  simpa only [pow_two,Nat.card_eq_fintype_card,mul_comm] using h

end BitGenusAbelCount
set_option linter.hashCommand false in
#print axioms BitGenusAbelCount.count
