module

public import EllipticFrobeniusForms
public import EllipticOrdinaryTarget

@[expose] public section

/-! Astra 6.2. The ordinary Deligne comparison is stated as transport of
actual short-model isomorphism classes and rational automorphisms to integral
rank-two Frobenius modules. The finite reduced-form mass follows in the kernel. -/

noncomputable section
namespace EllipticOrdinaryDeligne
open Finset EllipticReducedKronecker EllipticGaussReduction EllipticGaussUnique
open EllipticGaussRootForms EllipticGaussStabilizers EllipticFrobeniusForms
open EllipticClassNumberTarget EllipticOrdinaryTarget EllipticTraceExceptions
open scoped Classical BigOperators FastEllipticShortOrbits
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

abbrev Curves (p m : ℕ) [Fact p.Prime] :=
  FastEllipticShortOrbits.Classes (ZMod p) (fun k=>k∈({m}:Finset ℕ))

abbrev Models (p m : ℕ) := Positive (p:ℤ) (EllipticTraceExceptions.trace p m)

/-- At a fixed ordinary prime and trace, essential surjectivity, reflection of
isomorphism classes, and preservation of rational automorphisms. The integral
matrix models carry both F and its integral V=trace−F. -/
structure Transport (p m : ℕ) [Fact p.Prime] where
  lattice : Curves p m → Models p m
  essential : ∀ M : Models p m,∃ c : Curves p m,∃ B : Basis,conj (lattice c).1 B=M.1
  reflect : ∀ c d : Curves p m,(∃ B : Basis,conj (lattice c).1 B=(lattice d).1) → c=d
  aut : ∀ c : Curves p m,Nonempty (FastEllipticShortOrbits.Auto c ≃ MatrixAuto (lattice c).1)

def OrdinaryComparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ m : ℕ,FastEllipticPublished.centred p m →
    ordinaryTrace p m → Nonempty (Transport p m)

def normalForm {p t : ℤ} (negative : t^2-4*p<0) (M : Positive p t) :
    {r : ↥(finiteForms (t^2-4*p)) × Basis // changeForm (associated M.1) r.2=r.1.1} := by
  apply Classical.choice
  have d : disc (associated M.1)=t^2-4*p := by rw [associatedDisc,M.2.1,M.2.2.1]
  have pos : 0<(associated M.1).1 := M.2.2.2
  obtain ⟨B,member⟩ := existence (associated M.1) pos (by rwa [d])
  rw [d] at member
  exact ⟨⟨(⟨changeForm (associated M.1) B,member⟩,B),rfl⟩⟩

def reducedClasses {p m : ℕ} [Fact p.Prime] (d0 : discriminant p m<0)
    (T : Transport p m) : Curves p m ≃ ↥(finiteForms (discriminant p m)) := by
  let F (c : Curves p m) := normalForm d0 (T.lattice c)
  let emit (c : Curves p m) : ↥(finiteForms (discriminant p m)) := (F c).1.1
  apply Equiv.ofBijective emit
  constructor
  · intro c d equal
    let B := (F c).1.2
    let C := (F d).1.2
    have cv : changeForm (associated (T.lattice c).1) B=(emit c).1 := (F c).2
    have dv : changeForm (associated (T.lattice d).1) C=(emit d).1 := (F d).2
    have eq : changeForm (associated (T.lattice c).1) (comp B (inverse C))=
        associated (T.lattice d).1 := by
      rw [←act_comp,cv,equal,←dv,act_inv]
    exact T.reflect c d ⟨_,(conjugacyIff _ _ _).mpr eq⟩
  · intro q
    have qr := membership.mp q.2
    let M : Models p m := positiveFormEquiv.symm ⟨q.1,qr.1,qr.2.1⟩
    have mF : associated M.1=q.1 :=
      congrArg Subtype.val (positiveFormEquiv.apply_symm_apply ⟨q.1,qr.1,qr.2.1⟩)
    obtain ⟨c,B,here⟩ := T.essential M
    have sourced := (conjugacyIff (T.lattice c) M B).mp here
    rw [mF] at sourced
    let C := (F c).1.2
    have cv : changeForm (associated (T.lattice c).1) C=(emit c).1 := (F c).2
    have moved : changeForm (emit c).1 (comp (inverse C) B)=q.1 := by
      rw [←act_comp,←cv,act_inv,sourced]
    have r := unique (comp (inverse C) B) (membership.mp (emit c).2)
      (show reduced (discriminant p m) (changeForm (emit c).1 (comp (inverse C) B)) by rwa [moved])
    exact ⟨c,Subtype.ext (r.symm.trans moved)⟩

def transportAuto (q : Form) (B : Basis) : Auto q ≃ Auto (changeForm q B) where
  toFun g := ⟨comp (inverse B) (comp g.1 B),by
    rw [act_comp,←comp_assoc B,inv_right,id_left,←act_comp,g.2]⟩
  invFun g := ⟨comp B (comp g.1 (inverse B)),by
    rw [←act_comp,←act_comp,g.2,act_inv]⟩
  left_inv g := by
    apply Subtype.ext
    change comp B (comp (comp (inverse B) (comp g.1 B)) (inverse B))=g.1
    rw [comp_assoc (inverse B),←comp_assoc B,inv_right,id_left,comp_assoc,inv_right,id_right]
  right_inv g := by
    apply Subtype.ext
    change comp (inverse B) (comp (comp B (comp g.1 (inverse B))) B)=g.1
    rw [comp_assoc B,←comp_assoc (inverse B),inv_left,id_left,comp_assoc,inv_left,id_right]

theorem weightAt {p m : ℕ} [Fact p.Prime] (d0 : discriminant p m<0)
    (T : Transport p m) (c : Curves p m) :
    FastEllipticWeightedSource.weight c=(weight ((reducedClasses d0 T) c).1:ℝ) := by
  let B := (normalForm d0 (T.lattice c)).1.2
  have eq : changeForm (associated (T.lattice c).1) B=((reducedClasses d0 T) c).1 :=
    (normalForm d0 (T.lattice c)).2
  let e := (Classical.choice (T.aut c)).trans ((stabilizers (T.lattice c)).trans (transportAuto _ B))
  have card := Nat.card_congr e
  rw [eq] at card
  rw [FastEllipticWeightedSource.weight,card,
    exactWeights (membership.mp ((reducedClasses d0 T) c).2)]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]

theorem mass {p m : ℕ} [Fact p.Prime] (d0 : discriminant p m<0) (T : Transport p m) :
    classMass p m=(H (discriminant p m):ℝ) := by
  unfold classMass
  change (∑c : Curves p m,FastEllipticWeightedSource.weight c)=(H (discriminant p m):ℝ)
  simp_rw [weightAt d0 T]
  calc
    _ = ∑q : ↥(finiteForms (discriminant p m)),(weight q.1:ℝ) :=
      Equiv.sum_comp (reducedClasses d0 T) _
    _ = _ := by
      rw [H,Rat.cast_sum]
      change (∑q∈(finiteForms (discriminant p m)).attach,(weight q.val:ℝ))=_
      exact sum_attach _ (fun q : Form=>(weight q:ℝ))

theorem fromOrdinaryDeligne (comparison : OrdinaryComparison) : OrdinaryDeuring := by
  intro p _ p3 m mid ord
  let T := Classical.choice (comparison p p3 m mid ord)
  exact mass (discrRange (Fact.out : p.Prime).pos mid).2.1 T

end EllipticOrdinaryDeligne

#print axioms EllipticOrdinaryDeligne.reducedClasses
#print axioms EllipticOrdinaryDeligne.mass
#print axioms EllipticOrdinaryDeligne.fromOrdinaryDeligne
