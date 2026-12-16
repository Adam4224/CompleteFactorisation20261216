module

public import BitGenusLatticeQuotient
public import BitGenusDoubleCover

@[expose] public section

/-! One Frobenius-equivariant description of the points over the quadratic
extension supplies both fixed groups. The integral argument cancels each
factor of F²−1 in the lattice before passing to its quotient. -/
noncomputable section
namespace BitGenusQuadraticPoints
open LPPActualPicard LPPNativeDeligne LPPInvertibleLattice LPPDeligneFrobenius
open LPPWeilBox BitGenusLatticeQuotient BitGenusDoubleCover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

variable {M A : Type} [AddCommGroup M]

theorem cancel (u v : Module.End ℤ M) (iu : Function.Injective u)
    (iv : Function.Injective v) (comm : ∀ x, u (v x) = v (u x))
    (j : M → A) (G : A → A) (covers : ∀ y, G y = y → ∃ x, j x = y)
    (kernel : ∀ x y, j x = j y ↔ ∃ z, u (v z) = x - y)
    (fixed : ∀ x, G (j x) = j x ↔ j (u x) = j 0) :
    Nonempty (Fix G ≃ (M ⧸ LinearMap.range u)) := by
  have iff_fixed (x : M) : G (j x) = j x ↔ ∃ z, v z = x := by
    rw [fixed,kernel,sub_zero]
    simp only [iu.eq_iff]
  let f : M → Fix G := fun x => ⟨j (v x),(iff_fixed _).mpr ⟨x,rfl⟩⟩
  have eq (x y : M) : f x = f y ↔
      (Submodule.Quotient.mk x : M ⧸ LinearMap.range u) = Submodule.Quotient.mk y := by
    rw [Subtype.ext_iff,Submodule.Quotient.eq]
    change j (v x) = j (v y) ↔ ∃ z, u z = x - y
    rw [kernel, ← map_sub]
    simp only [comm,iv.eq_iff]
  have surj : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := covers y hy
    obtain ⟨z,hz⟩ := (iff_fixed x).mp hy
    exact ⟨z,Subtype.ext (congrArg j hz)⟩
  let g : Fix G → M ⧸ LinearMap.range u := fun y => Submodule.Quotient.mk (surj y).choose
  have hg (x : M) : g (f x) = Submodule.Quotient.mk x :=
    (eq _ _).mp (surj (f x)).choose_spec
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    rw [hg,hg] at h
    exact (eq a b).mpr h
  · intro z
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range u) z
    exact ⟨f x,hg x⟩

variable {p : ℕ} {a b : ℤ}

abbrev operator (I : Pairs p a b) (s : ℤ) :=
  algebraMap ℤ (Module.End ℤ I.1.ideal) s - frobeniusI p a b I.1.ideal

theorem injective (R : Regular p a b) (I : Pairs p a b) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Function.Injective (operator I s) := by
  have free := freeRankFour R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let : Module.Free ℤ I.1.ideal := free.1
  let : Module.Finite ℤ I.1.ideal := free.2.1
  have h : (frobeniusI p a b I.1.ideal).charpoly = weilPolynomial p a b :=
    (LinearMap.charpoly_toMatrix _ (latticeBasis R I)).symm.trans (integral_charpoly R I)
  have pos : 0 < (weilPolynomial p a b).eval s := by
    rcases hs with rfl|rfl
    · rw [evalOne]
      exact positive R.large R.box
    · have neg : InBox p (-a) b :=
        ⟨neg_le_neg R.box.2.1,by have := R.box.1; omega,R.box.2.2.1.neg,R.box.2.2.2⟩
      rw [show (weilPolynomial p a b).eval (-1) = orderValue p (-a) b by
        simp [weilPolynomial,orderValue]; ring]
      exact positive R.large neg
  rw [← h,LinearMap.eval_charpoly] at pos
  exact LinearMap.ker_eq_bot.mp (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr pos.ne'))

/-- A presentation of the group of quadratic-extension points, with
Frobenius and its negative acting on the same representatives. -/
structure Presentation (I : Pairs p a b) (G H : A → A) where
  j : I.1.ideal → A
  image : ∀ y, G (G y) = y ↔ ∃ x, j x = y
  kernel : ∀ x y, j x = j y ↔ ∃ z, frobeniusI p a b I.1.ideal
    (frobeniusI p a b I.1.ideal z) - z = x - y
  action : ∀ x, G (j x) = j (frobeniusI p a b I.1.ideal x)
  negative : ∀ x, H (j x) = j (-(frobeniusI p a b I.1.ideal x))
  square : ∀ y, H (H y) = G (G y)

theorem both (R : Regular p a b) {I : Pairs p a b} {G H : A → A}
    (D : Presentation I G H) :
    Nonempty (Fix G ≃ Points I 1) ∧ Nonempty (Fix H ≃ Points I (-1)) := by
  let F := frobeniusI p a b I.1.ideal
  have u (x : I.1.ideal) : operator I 1 x = x - F x := by simp [operator,F]
  have v (x : I.1.ideal) : operator I (-1) x = -x - F x := by simp [operator,F]
  have uv (x : I.1.ideal) : operator I 1 (operator I (-1) x) = F (F x) - x := by
    rw [u,v,map_sub,map_neg]; abel
  have vu (x : I.1.ideal) : operator I (-1) (operator I 1 x) = F (F x) - x := by
    rw [v,u,map_sub]; abel
  have iu := injective R I 1 (.inl rfl)
  have iv := injective R I (-1) (.inr rfl)
  constructor
  · refine cancel _ _ iu iv (fun x => (uv x).trans (vu x).symm) D.j G
      (fun y h => (D.image y).mp ((congrArg G h).trans h)) ?_ ?_
    · intro x y
      simp only [uv,F,D.kernel]
    · intro x
      rw [D.action,eq_comm (a := D.j (F x)),D.kernel,D.kernel,u,sub_zero]
  · refine cancel _ _ iv iu (fun x => (vu x).trans (uv x).symm) D.j H
      (fun y h => (D.image y).mp ((D.square y).symm.trans ((congrArg H h).trans h))) ?_ ?_
    · intro x y
      simp only [vu,F,D.kernel]
    · intro x
      rw [D.negative,D.kernel,D.kernel,v,sub_zero]
      change (∃ z, F (F z) - z = -F x - x) ↔ _
      rw [show -F x - x = -x - F x by abel]

end BitGenusQuadraticPoints
set_option linter.hashCommand false in
#print axioms BitGenusQuadraticPoints.both
