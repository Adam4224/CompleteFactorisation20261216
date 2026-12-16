module

public import BitGenusCMLocalSamples

@[expose] public section

/-! Uniform fixed-point bound for mutually rational correspondences between subsets of the theta section. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K]  {n m i j : ℕ}

variable {I G : Type} [AddCommGroup G] {W : G → I → K} {D : Model W}
variable {d e : ℕ} {Y : X → D.Carrier}

variable {Z P : X → D.Carrier}


open HomRing
theorem rigid [Infinite K] (g : D.Regular) (bd : Bounded W) {F} (p : Form 1 F)
    {z} (nz : F (W z) ≠ 0) (c : Curve D (Set.range Y))
    (sub : ∀ x, F (D.vec (Y x)) = 0) (tz : ∀ x, F (D.vec (Z x)) = 0)
    (fw : Local D Y Z) (bw : Local D Z Y) {x} (ne : Y x ≠ Z x)
    {k : ℕ} (w : Fin k → X) (inj : Function.Injective (Y ∘ w))
    (eq : ∀ i, Y (w i) = Z (w i)) : k ≤ 2048 := by
  let t := insert x (Finset.univ.image w)
  let s := t.image Y ∪ t.image Z
  obtain ⟨A,B,a,b,h,l⟩ := separating s
  obtain ⟨d,P,pP,u,hu,e⟩ := fw.samples t
  obtain ⟨m,Q,pQ,v,hv,f⟩ := bw.samples t
  let U := {y | B (D.vec (Y y)) ≠ 0 ∧ B (D.vec (Z y)) ≠ 0 ∧ u y ≠ 0 ∧ v y ≠ 0}
  have hY (y) (hy : y ∈ t) : Y y ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem Y hy)
  have hZ (y) (hy : y ∈ t) : Z y ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem Z hy)
  have good (y) (hy : y ∈ t) : y ∈ U := ⟨h _ (hY y hy),h _ (hZ y hy),hu y hy,hv y hy⟩
  have tx : x ∈ t := Finset.mem_insert_self _ _
  have tw (i) : w i ∈ t := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let Y' := fun y : U => Y y.val
  let Z' := fun y : U => Z y.val
  have cc : Curve D (Set.range Y') := by
    have e₁ (y) : B (P (D.vec (Y y))) = u y * B (D.vec (Z y)) := by rw [e,b.scale,pow_one]
    have e₂ (y) : B (Q (P (D.vec (Y y)))) = u y^m * (v y * B (D.vec (Y y))) := by
      have r : Q (u y • D.vec (Z y)) = u y^m • Q (D.vec (Z y)) :=
        funext fun i => (pQ i).scale _ _
      rw [e,r,f,b.scale,b.scale,pow_one,pow_one]
    have cut := (b.comp pP).mul ((b.comp pQ).comp pP)
    have tst (y) : B (P (D.vec (Y y))) * B (Q (P (D.vec (Y y)))) ≠ 0 ↔ y ∈ U := by
      rw [e₁,e₂]
      simp only [U,Set.mem_ofPred_eq,mul_ne_zero_iff]
      exact ⟨fun q => ⟨q.2.2.2,q.1.2,q.1.1,q.2.2.1⟩,
        fun q => ⟨⟨q.2.2.1,q.2.1⟩,pow_ne_zero _ q.2.2.1,q.2.2.2,q.1⟩⟩
    have ss : Set.range Y' ⊆ Set.range Y := by rintro _ ⟨i,rfl⟩;exact ⟨i.val,rfl⟩
    refine ⟨(c.many cut _ ⟨x,rfl⟩ ((tst x).mpr (good x tx))).mono ?_,
      fun _ _ r y hy j => (c.2 r y (ss hy) j).subset (fun _ q => ⟨ss q.1,q.2⟩)⟩
    rintro _ ⟨⟨y,rfl⟩,q⟩
    exact ⟨⟨y,(tst y).mp q⟩,rfl⟩
  have o (y : U) : B (D.vec (Y' y)) ≠ 0 := y.property.1
  have q (y : U) : B (D.vec (Z' y)) ≠ 0 := y.property.2.1
  refine fixed_bound g bd p nz cc (Z := Z') (fun y => sub y.val) (fun y => tz y.val)
    (plain a b o) (pull a b q pP (fun y => ⟨_,y.property.2.2.1,e _⟩))
    (pull a b o pQ (fun y => ⟨_,y.property.2.2.2,f _⟩)) (plain a b q)
    (y := ⟨x,good x tx⟩) (fun t => ne (l (hY x tx) (hZ x tx) t))
    (fun i => ⟨w i,good _ (tw i)⟩) (fun i j e => inj (l (hY _ (tw i)) (hY _ (tw j)) e))
    (fun i => congrArg (quot D A B) (eq i))
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.rigid
