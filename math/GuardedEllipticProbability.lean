module

public import GuardedEllipticTrial

@[expose] public section

/-! Astra 6.2. The exact CRT lift count and the finite transfer of
Lenstra's two raw-triple bounds to the native guarded trial. -/

namespace GuardedEllipticProbability
open GenusTwoCompositeDraw GuardedCantorArithmetic GuardedEllipticStages GuardedEllipticTrial

def drawProduct (R : Type*) : Draw R ≃ R×R×R where
  toFun t := (t.A,t.x,t.y)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv t := by cases t; rfl
  right_inv x := by cases x; rfl

instance finiteDraw {R : Type*} [Finite R] : Finite (Draw R) :=
  Finite.of_injective (drawProduct R) (drawProduct R).injective

theorem drawCard (R : Type*) : Nat.card (Draw R)=(Nat.card R)^3 := by
  rw [Nat.card_congr (drawProduct R), Nat.card_prod, Nat.card_prod]
  ring

def drawCongr (f : R ≃ S) : Draw R ≃ Draw S where
  toFun := Draw.map f
  invFun := Draw.map f.symm
  left_inv t := by cases t; simp [Draw.map]
  right_inv t := by cases t; simp [Draw.map]

def separate (P Q L : Type*) : Draw ((P×Q)×L) ≃ (Draw P×Draw Q)×Draw L where
  toFun t := ((t.map (fun x => x.1.1),t.map (fun x => x.1.2)),t.map Prod.snd)
  invFun t := ⟨((t.1.1.A,t.1.2.A),t.2.A),((t.1.1.x,t.1.2.x),t.2.x),((t.1.1.y,t.1.2.y),t.2.y)⟩
  left_inv t := by cases t; rfl
  right_inv t := by rcases t with ⟨⟨⟨_,_,_⟩,⟨_,_,_⟩⟩,⟨_,_,_⟩⟩; rfl

/-- Every original coefficient triple is a pair of prime-field
triples with an independent triple of hidden lift coordinates. -/
def drawCRT {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n) (cop : p.Coprime q) :
    Draw (ZMod n) ≃ (Draw (ZMod p)×Draw (ZMod q))×Draw (Fin (n/(p*q))) :=
  (drawCongr (scalarCRT h cop)).trans (separate _ _ _)

theorem drawCRTLeft {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n)
    (cop : p.Coprime q) (t : Draw (ZMod n)) :
    (drawCRT h cop t).1.1=t.reduced ((dvd_mul_right p q).trans h) := by
  cases t
  simp [drawCRT, drawCongr, separate, Draw.reduced, Draw.map, scalarCRTLeft]

theorem drawCRTRight {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n)
    (cop : p.Coprime q) (t : Draw (ZMod n)) :
    (drawCRT h cop t).1.2=t.reduced ((dvd_mul_left q p).trans h) := by
  cases t
  simp [drawCRT, drawCongr, separate, Draw.reduced, Draw.map, scalarCRTRight]

def TargetGood {R : Type*} [Field R] (y w : ℕ) (t : Draw R) : Prop :=
  t.curve.Δ≠0 ∧ Nat.card t.curve.toAffine.Point≤upper y ∧
    ∀ r∈(Nat.card t.curve.toAffine.Point).primeFactors,r≤w

def SecondGood {R : Type*} [Field R] (r : ℕ) (t : Draw R) : Prop :=
  t.curve.Δ≠0 ∧ (Nat.card t.curve.toAffine.Point).Coprime r

noncomputable def selected {R : Type*} [Field R] [DecidableEq R] [Finite R] {y w : ℕ}
    (t : {x : Draw R // TargetGood y w x}) :
    Transition (t.val.point t.property.1) (printedStages y w) :=
  targetTransition t.val t.property.1 y w t.property.2.1 t.property.2.2

theorem selectedPrime {R : Type*} [Field R] [DecidableEq R] [Finite R] {y w : ℕ}
    (t : {x : Draw R // TargetGood y w x}) : (selected t).r.Prime := by
  apply printedStagePrime (y := y) (w := w)
  have split := congrArg (fun xs : List ℕ => (selected t).r∈xs) (selected t).split
  exact split.mpr (by simp)

def Succeeds {n : ℕ} (y w : ℕ) (t : Draw (ZMod n)) : Prop :=
  ∃ d, proper n d ∧ trial y w t=.factor d

private noncomputable def embedFinite {T : Type*} [Finite T] (L : ℕ) (lower : L≤Nat.card T) :
    Fin L ↪ T := by
  letI := Fintype.ofFinite T
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ←Nat.card_eq_fintype_card]
  exact lower

/-- Given the target triple count and an integer lower bound for the
second triple count at every prime stage, the literal native trial has
at least the product of these counts times the CRT lift count. -/
theorem rawSuccessCount {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    [Fact p.Prime] [Fact q.Prime] (divides : p*q∣n) (cop : p.Coprime q) (y w G L : ℕ)
    (target : G≤Nat.card {t : Draw (ZMod p) // TargetGood y w t})
    (second : ∀ r : ℕ, r.Prime → L≤Nat.card {t : Draw (ZMod q) // SecondGood r t}) :
    G*L*(n/(p*q))^3 ≤ Nat.card {t : Draw (ZMod n) // Succeeds y w t} := by
  classical
  letI : DecidableEq (ZMod p) := ZMod.decidableEq p
  let left : Fin G ↪ {t : Draw (ZMod p) // TargetGood y w t} := embedFinite G target
  let right (u : Fin G) : Fin L ↪ {t : Draw (ZMod q) // SecondGood (selected (left u)).r t} :=
    embedFinite L (second _ (selectedPrime (left u)))
  let crt := drawCRT divides cop
  let convert (u : (Fin G×Fin L)×Draw (Fin (n/(p*q)))) :=
    ((left u.1.1 |>.val,right u.1.1 u.1.2 |>.val),u.2)
  let witness (u : (Fin G×Fin L)×Draw (Fin (n/(p*q)))) := crt.symm (convert u)
  have checked (u) : Succeeds y w (witness u) := by
    let hp := (dvd_mul_right p q).trans divides
    let hq := (dvd_mul_left q p).trans divides
    have image : crt (witness u)=convert u := crt.apply_symm_apply _
    have l : (witness u).reduced hp = (left u.1.1).val := by
      rw [←drawCRTLeft divides cop, show drawCRT divides cop (witness u)=convert u from image]
    have r : (witness u).reduced hq = (right u.1.1 u.1.2).val := by
      rw [←drawCRTRight divides cop, show drawCRT divides cop (witness u)=convert u from image]
    have trg : TargetGood y w ((witness u).reduced hp) := l ▸ (left u.1.1).property
    let actual := selected (⟨(witness u).reduced hp,trg⟩ : {t // TargetGood y w t})
    have same : (⟨(witness u).reduced hp,trg⟩ : {t // TargetGood y w t})=left u.1.1 :=
      Subtype.ext l
    have stage : actual.r=(selected (left u.1.1)).r := by rw [show actual=selected _ from rfl, same]
    have sg : SecondGood actual.r ((witness u).reduced hq) := by
      rw [r,stage]
      exact (right u.1.1 u.1.2).property
    exact trialFactorReduced hp hq (witness u) y w trg.1 sg.1 actual sg.2
  have injective : Function.Injective witness := by
    rintro ⟨⟨u,v⟩,l⟩ ⟨⟨u',v'⟩,l'⟩ same
    have image := crt.symm.injective same
    have first : u=u' := left.injective (Subtype.ext (congrArg (fun x => x.1.1) image))
    subst u'
    have next : v=v' := (right u).injective (Subtype.ext (congrArg (fun x => x.1.2) image))
    subst v'
    have lifts : l=l' := congrArg Prod.snd image
    rw [lifts]
  have count := Nat.card_le_card_of_injective
    (fun u => (⟨witness u,checked u⟩ : {t : Draw (ZMod n) // Succeeds y w t}))
    (fun _ _ eq => injective (congrArg Subtype.val eq))
  simpa [Nat.card_prod, drawCard] using count

end GuardedEllipticProbability
