module

public import ClassRepresentativeSwitch
public import PublicComplete
public import PublicNormCongruence

@[expose] public section

/-! Astra 6.2. One ramified switch gives the half lower bound for any
modulus split into two odd coprime blocks, including blocks containing
several distinct primes. -/

noncomputable section
namespace KalaiCompositeHalving
open Finset RamifiedTranslation
open scoped Classical BigOperators nonZeroDivisors

def proper (N d : ℕ) : Prop := 1 < d ∧ d < N ∧ d ∣ N
def separates {N : ℕ} (x y : ZMod N) : Prop := proper N ((y - x).val.gcd N)
def sameSign {α : Type*} [Neg α] (x y : α) : Prop := x = y ∨ x = -y

private theorem sign_symm {α : Type*} [InvolutiveNeg α] {x y : α} :
    sameSign x y → sameSign y x := by
  rintro (e | e)
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, neg_neg])

private theorem sign_trans {α : Type*} [InvolutiveNeg α] {x y z : α} :
    sameSign x y → sameSign y z → sameSign x z := by
  rintro (a | a) (b | b)
  · exact Or.inl (a.trans b)
  · exact Or.inr (a.trans b)
  · exact Or.inr (a.trans (congrArg Neg.neg b))
  · exact Or.inl (by rw [a, b, neg_neg])

private theorem sign_left_mul {α : Type*} [Ring α] (r : α) {x y : α} :
    sameSign x y → sameSign (r * x) (r * y) := by
  rintro (e | e)
  · exact Or.inl (congrArg (r * ·) e)
  · exact Or.inr (by rw [e, mul_neg])

theorem loss_global_sign {N : ℕ} [NeZero N] {x y : ZMod N}
    (same : y ^ 2 = x ^ 2) (lost : ¬ separates x y) : sameSign y x := by
  by_cases h : y - x = 0
  · exact Or.inl (sub_eq_zero.mp h)
  · have hu : IsUnit (y - x) := by
      by_contra hn
      obtain ⟨hd, hl, hs⟩ := PublicComplete.guard (y - x) h hn
      exact lost ⟨hl, hs, hd⟩
    have he : (y - x) * (y + x) = (y - x) * 0 := by
      linear_combination same
    exact Or.inr (eq_neg_of_add_eq_zero_left (hu.mul_left_cancel he))

private theorem opposite_one {n : ℕ} (hn : 2 < n) : (-(1 : ZMod n)) ≠ 1 := by
  intro h
  have ht : ((2 : ℕ) : ZMod n) = 0 := by
    push_cast
    linear_combination -h
  have hd := (ZMod.natCast_eq_zero_iff 2 n).mp ht
  exact (Nat.not_le.mpr hn) (Nat.le_of_dvd (by decide) hd)

theorem ratio_ne_sign {u v : ℕ} (hu : 2 < u) (hv : 2 < v) (cop : u.Coprime (3 * v)) :
    ¬ sameSign (switchRatio u v cop : A u v) 1 := by
  obtain ⟨hl, hr⟩ := localSigns u v cop
  rintro (h | h)
  · rw [h, map_one] at hl
    exact opposite_one hu hl.symm
  · rw [h, map_neg, map_one] at hr
    exact opposite_one hv hr

theorem switch_of_loss {N : ℕ} [NeZero N] {x y z ratio : ZMod N}
    (hx : IsUnit x) (hry : y ^ 2 = x ^ 2) (hrz : z ^ 2 = x ^ 2)
    (hr : ¬ sameSign ratio 1) (hswitch : sameSign z (ratio * y))
    (loss : ¬ separates x y) : separates x z := by
  by_contra hl
  have h1 := sign_left_mul ratio (loss_global_sign hry loss)
  have h2 := sign_trans (sign_symm (sign_trans hswitch h1)) (loss_global_sign hrz hl)
  apply hr
  rcases h2 with h | h
  · exact Or.inl (hx.mul_right_cancel (by simpa only [one_mul] using h : ratio * x = 1 * x))
  · exact Or.inr (hx.mul_right_cancel (by simpa only [neg_one_mul] using h : ratio * x = -1 * x))

theorem ramified_switch_of_loss {u v : ℕ} [NeZero (u * v)]
    (hu : 2 < u) (hv : 2 < v) (cop : u.Coprime (3 * v))
    {x y z : A u v} (hx : IsUnit x) (hry : y ^ 2 = x ^ 2) (hrz : z ^ 2 = x ^ 2)
    (h : sameSign z ((switchRatio u v cop : A u v) * y)) (lost : ¬ separates x y) :
    separates x z :=
  switch_of_loss hx hry hrz (ratio_ne_sign hu hv cop) h lost

/-- Count the whole public fibre. Early factor exits are winners and,
among the other tapes, a loss always switches to a win. -/
theorem half_with_early {Ω : Type*} [Fintype Ω] {N : ℕ} [NeZero N]
    (flip : Ω → Ω) (involution : Function.Involutive flip)
    (early : Ω → Prop) (x ratio : ZMod N) (y : Ω → ZMod N) (hx : IsUnit x)
    (hr : ¬ sameSign ratio 1)
    (square : ∀ t, ¬ early t → y t ^ 2 = x ^ 2)
    (switch : ∀ t, ¬ early t → ¬ early (flip t) → sameSign (y (flip t)) (ratio * y t)) :
    Fintype.card Ω ≤ 2 * ((univ : Finset Ω).filter (fun t => early t ∨ separates x (y t))).card := by
  let win (t : Ω) : Prop := early t ∨ separates x (y t)
  have loss_pair (t : Ω) (lost : ¬ win t) : win (flip t) := by
    by_cases h : early (flip t)
    · exact Or.inl h
    · have he : ¬ early t := fun ht => lost (Or.inl ht)
      exact Or.inr (switch_of_loss hx (square t he) (square _ h) hr (switch t he h)
        (fun w => lost (Or.inr w)))
  have hcard : ((univ : Finset Ω).filter (fun t => ¬ win t)).card ≤
      ((univ : Finset Ω).filter win).card := by
    apply card_le_card_of_injOn flip
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, loss_pair t (mem_filter.mp ht).2⟩
    · intro a _ b _ e
      exact involution.injective e
  have htot := (univ : Finset Ω).card_filter_add_card_filter_not win
  rw [card_univ] at htot
  change Fintype.card Ω ≤ 2 * ((univ : Finset Ω).filter win).card
  omega

section ActualClass

open PrivateLocalization PrivateRepresentative PrivateIdealNorm
variable {u v : ℕ} [IsDomain (R u v)] [Nontrivial (A u v)] [NeZero (u * v)]

structure NormRep (u v : ℕ) [IsDomain (R u v)] where
  unitIdeal : FI (R u v)
  integral : Ideal (R u v)
  integralEq : (unitIdeal : frac (R u v)) = integral
  norm : ℕ
  normCert : witness integral norm

def NormRep.classOf (I : NormRep u v) : ClassGroup (R u v) := ClassGroup.mk (FractionRing (R u v)) I.unitIdeal

def Half (I J : NormRep u v) :=
  {c : ClassGroup (R u v) // I.classOf * c ^ 2 = J.classOf}

def RawFibre {ι : Type*} (I : NormRep u v) (J : ι → NormRep u v) := ∀ i, Half I (J i)

structure RowReduction (I J : NormRep u v) (c : ClassGroup (R u v)) where
  T : NormRep u v
  classEq : T.classOf = c
  normUnit : IsUnit (T.norm : A u v)
  γ : (Local (eval u v))ˣ
  relation : reduces (eval u v) I.unitIdeal T.unitIdeal J.unitIdeal γ

def RowReduction.value {I J : NormRep u v} {c : ClassGroup (R u v)}
    (r : RowReduction I J c) : A u v := root r.γ r.T.norm

private theorem RowReduction.same {I J : NormRep u v} {c d : ClassGroup (R u v)}
    (hD : -3 * (u : ℤ) * (v : ℤ) ≤ -2) (a : RowReduction I J c) (b : RowReduction I J d)
    (hc : c = d) : sameSign b.value a.value := by
  obtain ⟨l, hi, hn⟩ := localOfClass a.T.integralEq b.T.integralEq a.T.normCert b.T.normCert
    a.normUnit b.normUnit (a.classEq.trans (hc.trans b.classEq.symm))
  exact independent hD a.γ b.γ l a.relation b.relation hi hn

private theorem sign_mul {α : Type*} [Ring α] {a a' b b' : α}
    (ha : sameSign a a') (hb : sameSign b b') : sameSign (a * b) (a' * b') := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [sameSign, ha, hb]

private theorem sign_prod {α ι : Type*} [CommRing α] (s : Finset ι) (a b : ι → α)
    (h : ∀ i ∈ s, sameSign (a i) (b i)) :
    sameSign (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact sign_mul (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

private def moveHalf {I J : NormRep u v} (s : ClassGroup (R u v)) (hs : s ^ 2 = 1)
    (x : Half I J) : Half I J :=
  ⟨x.val * s, by rw [mul_pow, hs, mul_one]; exact x.property⟩

private def flipRaw {ι : Type*} {I : NormRep u v} {J : ι → NormRep u v}
    (pivot : ι) (s : ClassGroup (R u v)) (hs : s ^ 2 = 1) (t : RawFibre I J) :
    RawFibre I J := Function.update t pivot (moveHalf s hs (t pivot))

private theorem flipRaw_involutive {ι : Type*} {I : NormRep u v} {J : ι → NormRep u v}
    (pivot : ι) (s : ClassGroup (R u v)) (hs : s ^ 2 = 1) :
    Function.Involutive (flipRaw (I := I) (J := J) pivot s hs) := by
  intro t
  funext i
  by_cases h : i = pivot
  · subst i
    simp only [flipRaw, Function.update, dite_eq_left rfl]
    apply Subtype.ext
    change (t pivot).val * s * s = (t pivot).val
    have hm : s * s = 1 := by simpa only [pow_two] using hs
    calc
      _ = (t pivot).val * (s * s) := mul_assoc _ _ _
      _ = (t pivot).val * 1 := congrArg ((t pivot).val * ·) hm
      _ = _ := mul_one _
  · simp [flipRaw, Function.update, h]

def prodRoot {ν : Type*} [Fintype ν] (I : NormRep u v)
    (h : ν → A u v) : A u v :=
  (I.norm : A u v) ^ (Fintype.card ν / 2) * ∏ i, h i

private theorem prodRoot_square {ν : Type*} [Fintype ν] (I : NormRep u v)
    (h : ν → A u v) (target : ν → A u v) (parity : Even (Fintype.card ν))
    (hs : ∀ i, (I.norm : A u v) * (h i) ^ 2 = target i) :
    (prodRoot I h) ^ 2 = ∏ i, target i := by
  have he : (Fintype.card ν / 2) * 2 = Fintype.card ν := by
    obtain ⟨k, hk⟩ := parity
    omega
  simp only [prodRoot, mul_pow, ← pow_mul, he, ← prod_pow]
  have hconst : (∏ _ : ν, (I.norm : A u v)) = (I.norm : A u v) ^ Fintype.card ν := by simp
  rw [← hconst, ← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => hs i)

def compareValue {ι ν : Type*} [Fintype ν] {I : NormRep u v} {J : ι → NormRep u v}
    (source : ν ↪ ι) (early : RawFibre I J → Prop)
    (data : ∀ t, ¬ early t → ∀ i, RowReduction I (J (source i)) (t (source i)).val)
    (t : RawFibre I J) : A u v :=
  if h : ¬ early t then prodRoot I (fun i => (data t h i).value) else 0

/-- A single actual ramified translation on the marked raw class suffices
for the half lower bound on the whole endpoint fibre. All unselected and
unread raw coordinates remain in the count. -/
theorem actual_class_fibre_half {ι ν : Type*} [Fintype ν]
    (hu : 2 < u) (hv : 2 < v) (cop : u.Coprime (3 * v))
    (I : NormRep u v) (J : ι → NormRep u v)
    [Fintype (RawFibre I J)] (source : ν ↪ ι) (mark : ν)
    (early : RawFibre I J → Prop)
    (data : ∀ t, ¬ early t → ∀ i, RowReduction I (J (source i)) (t (source i)).val)
    (parity : Even (Fintype.card ν))
    (iu : IsUnit (I.norm : A u v)) (ju : ∀ i, IsUnit ((J (source i)).norm : A u v))
    (x : A u v) (square : x ^ 2 = ∏ i, ((J (source i)).norm : A u v)) :
    Fintype.card (RawFibre I J) ≤
      2 * ((univ : Finset (RawFibre I J)).filter
        (fun t => early t ∨ separates x (compareValue source early data t))).card := by
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have huZ : (0 : ℤ) < u := Int.natCast_pos.mpr hu0
  have hvZ : (0 : ℤ) < v := Int.natCast_pos.mpr hv0
  have hD : -3 * (u : ℤ) * (v : ℤ) ≤ -2 := by nlinarith only [mul_pos huZ hvZ]
  obtain ⟨V, _, hV, _, _, effect⟩ := ClassRepresentativeSwitch.switchedClass hu0 hv0 cop
  let s : ClassGroup (R u v) := ClassGroup.mk (FractionRing (R u v)) V
  let flip := flipRaw (I := I) (J := J) (source mark) s hV
  let r := (switchRatio u v cop : A u v)
  have hx : IsUnit x := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (square.symm ▸ Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => ju i))
  apply half_with_early flip (flipRaw_involutive _ _ _) early x r _ hx (ratio_ne_sign hu hv cop)
  · intro t ht
    rw [compareValue, dif_pos ht, square]
    apply prodRoot_square _ _ _ parity
    intro i
    let d := data t ht i
    exact (PublicNormCongruence.square hD I.integralEq d.T.integralEq (J (source i)).integralEq
      I.normCert d.T.normCert (J (source i)).normCert iu d.normUnit (ju i) d.γ d.relation).symm
  · intro t ht ht'
    simp only [compareValue, dif_pos ht, dif_pos ht']
    let a (i : ν) := data t ht i
    let b (i : ν) := data (flip t) ht' i
    have hp : sameSign (b mark).value (r * (a mark).value) := by
      have ha := (a mark).classEq
      have hb := (b mark).classEq
      have hclass : ClassGroup.mk (FractionRing (R u v)) ((a mark).T.unitIdeal * V) =
          ClassGroup.mk (FractionRing (R u v)) (b mark).T.unitIdeal := by
        rw [map_mul]
        change (a mark).T.classOf * s = (b mark).T.classOf
        rw [ha, hb]
        simp [flip, flipRaw, Function.update, moveHalf]
      exact effect I.unitIdeal (a mark).T.unitIdeal (b mark).T.unitIdeal (J (source mark)).unitIdeal
        (a mark).T.integral (b mark).T.integral (a mark).T.norm (b mark).T.norm
        (a mark).γ (b mark).γ (a mark).T.integralEq (b mark).T.integralEq
        (a mark).T.normCert (b mark).T.normCert (a mark).normUnit (b mark).normUnit hclass
        (a mark).relation (b mark).relation
    have hother (i : ν) (hi : i ∈ (univ : Finset ν).erase mark) :
        sameSign (b i).value (a i).value :=
      RowReduction.same hD (a i) (b i) (by
        have hne : source i ≠ source mark := source.injective.ne (ne_of_mem_erase hi)
        simp [flip, flipRaw, Function.update, hne])
    have hout := sign_prod (univ.erase mark) (fun i => (b i).value) (fun i => (a i).value) hother
    change sameSign (prodRoot I (fun i => (b i).value)) (r * prodRoot I (fun i => (a i).value))
    unfold prodRoot
    rw [← prod_erase_mul _ (fun i => (b i).value) (mem_univ mark),
      ← prod_erase_mul _ (fun i => (a i).value) (mem_univ mark)]
    have h := sign_left_mul ((I.norm : A u v) ^ (Fintype.card ν / 2)) (sign_mul hout hp)
    refine h.imp ?_ ?_
    · intro he
      rw [he]
      ac_rfl
    · intro he
      rw [he]
      apply congrArg Neg.neg
      ac_rfl

end ActualClass

end KalaiCompositeHalving

#print axioms KalaiCompositeHalving.loss_global_sign
#print axioms KalaiCompositeHalving.ratio_ne_sign
#print axioms KalaiCompositeHalving.ramified_switch_of_loss
#print axioms KalaiCompositeHalving.half_with_early
#print axioms KalaiCompositeHalving.actual_class_fibre_half
