module

public import BitGenusGeometricMark

@[expose] public section

/-! Counting Frobenius-stable orbits of an involution, including ramification.
A fixed orbit contributes two tagged points, even when it is a singleton. -/
noncomputable section
namespace BitGenusDoubleCover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
variable {X Y : Type}

abbrev Fix (F : X → X) := {x : X // F x = x}
abbrev Anti (F i : X → X) := {x : X // F x = i x}
abbrev Code (F i : X → X) := Fix F ⊕ Anti F i

def point {F i : X → X} : Code F i → X := Sum.elim Subtype.val Subtype.val

private theorem two {A : Type} (u v : A) (ne : u ≠ v) (all : ∀ z, z = u ∨ z = v) :
    Nat.card A = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨u,v,ne,Set.eq_univ_of_forall fun z => ?_⟩
  exact all z

theorem fiber_two {F i : X → X} (inv : Function.Involutive i)
    (comm : ∀ z, F (i z) = i (F z)) (P : X → Prop) (x : X)
    (stable : F x = x ∨ F x = i x) (orbit : ∀ z, P z ↔ z = x ∨ z = i x) :
    Nat.card {c : Code F i // P (point c)} = 2 := by
  have hx := (orbit x).mpr (.inl rfl)
  have hi := (orbit (i x)).mpr (.inr rfl)
  by_cases eq : i x = x
  · have fx : F x = x := stable.elim id (fun h => h.trans eq)
    refine two ⟨Sum.inl ⟨x,fx⟩,hx⟩ ⟨Sum.inr ⟨x,fx.trans eq.symm⟩,hx⟩ ?_ ?_
    · intro h
      have hh := congrArg Subtype.val h
      cases hh
    rintro ⟨(⟨z,hz⟩|⟨z,hz⟩),h⟩
    · exact .inl (Subtype.ext (congrArg Sum.inl (Subtype.ext
        (((orbit z).mp h).elim id (fun e => e.trans eq)))))
    · exact .inr (Subtype.ext (congrArg Sum.inr (Subtype.ext
        (((orbit z).mp h).elim id (fun e => e.trans eq)))))
  rcases stable with fx|fx
  · have fi : F (i x) = i x := (comm x).trans (congrArg i fx)
    refine two ⟨Sum.inl ⟨x,fx⟩,hx⟩ ⟨Sum.inl ⟨i x,fi⟩,hi⟩ ?_ ?_
    · intro h
      have hh := congrArg Subtype.val h
      exact eq (congrArg (point (F := F) (i := i)) hh.symm)
    rintro ⟨(⟨z,hz⟩|⟨z,hz⟩),h⟩
    · exact ((orbit z).mp h).imp (fun e => Subtype.ext (congrArg Sum.inl (Subtype.ext e)))
        (fun e => Subtype.ext (congrArg Sum.inl (Subtype.ext e)))
    · exfalso
      rcases (orbit z).mp h with rfl|rfl
      · exact eq (hz.symm.trans fx)
      · exact eq (fi.symm.trans (hz.trans (inv x)))
  · have fi : F (i x) = i (i x) := (comm x).trans (congrArg i fx)
    refine two ⟨Sum.inr ⟨x,fx⟩,hx⟩ ⟨Sum.inr ⟨i x,fi⟩,hi⟩ ?_ ?_
    · intro h
      have hh := congrArg Subtype.val h
      exact eq (congrArg (point (F := F) (i := i)) hh.symm)
    rintro ⟨(⟨z,hz⟩|⟨z,hz⟩),h⟩
    · exfalso
      rcases (orbit z).mp h with rfl|rfl
      · exact eq (fx.symm.trans hz)
      · exact eq (hz.symm.trans (fi.trans (inv x)))
    · exact ((orbit z).mp h).imp (fun e => Subtype.ext (congrArg Sum.inr (Subtype.ext e)))
        (fun e => Subtype.ext (congrArg Sum.inr (Subtype.ext e)))

def project {F i : X → X} {G : Y → Y} (d : X → Y)
    (same : ∀ x, d (i x) = d x) (comm : ∀ x, d (F x) = G (d x)) (c : Code F i) : Fix G :=
  ⟨d (point c), by
    rcases c with ⟨x,h⟩|⟨x,h⟩
    · exact (comm x).symm.trans (congrArg d h)
    · exact (comm x).symm.trans ((congrArg d h).trans (same x))⟩

theorem regular {F i : X → X} {G : Y → Y} (inv : Function.Involutive i)
    (fi : ∀ z, F (i z) = i (F z)) (d : X → Y)
    (same : ∀ x, d (i x) = d x) (comm : ∀ x, d (F x) = G (d x))
    (surj : Function.Surjective d) (y : Fix G)
    (sep : ∀ x, d x = y.val → ∀ z, d z = y.val → z = x ∨ z = i x) :
    Nat.card {c : Code F i // project d same comm c = y} = 2 := by
  obtain ⟨x,hx⟩ := surj y.val
  have stable := sep x hx (F x) (by rw [comm,hx,y.property])
  have orb (z : X) : d z = y.val ↔ z = x ∨ z = i x :=
    ⟨sep x hx z,fun h => h.elim (fun e => e ▸ hx) (fun e => e ▸ (same x).trans hx)⟩
  have eq : (fun c : Code F i => project d same comm c = y) =
      (fun c => d (point c) = y.val) := by
    funext c
    exact propext Subtype.ext_iff
  rw [eq]
  exact fiber_two inv fi (fun z => d z = y.val) x stable orb

theorem total {A B : Type} [Finite A] [Finite B] (f : A → B) :
    let _ := Fintype.ofFinite B
    Nat.card A = ∑ y : B, Nat.card {x // f x = y} := by
  let _ := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

theorem double {F i : X → X} {G : Y → Y} [Finite (Fix F)] [Finite (Anti F i)] [Finite (Fix G)]
    (inv : Function.Involutive i) (fi : ∀ z, F (i z) = i (F z)) (d : X → Y)
    (comm : ∀ x, d (F x) = G (d x)) (surj : Function.Surjective d)
    (fibers : ∀ x z, d z = d x ↔ z = x ∨ z = i x) :
    Nat.card (Fix F) + Nat.card (Anti F i) = 2 * Nat.card (Fix G) := by
  let _ := Fintype.ofFinite (Fix G)
  have same (x : X) := (fibers x (i x)).mpr (.inr rfl)
  have h (y : Fix G) := regular inv fi d same comm surj y
    (fun x hx z hz => (fibers x z).mp (hz.trans hx.symm))
  rw [← Nat.card_sum, total (project d same comm)]
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card,mul_comm]

end BitGenusDoubleCover
set_option linter.hashCommand false in
#print axioms BitGenusDoubleCover.double
