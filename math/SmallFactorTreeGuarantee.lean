module

public import SmallFactorDispatcher
public import SmallFactorTreePrice

@[expose] public section

/-! Astra 6.2. Whole-input failure for the adaptive, bounded genus-two
factor tree on its original fair bits, including partial extraction. -/
noncomputable section
namespace SmallFactorTreeGuarantee
open Filter Finset SmallFactorBranch SmallFactorPreparation SmallFactorDispatcher
open GuardedCantorArithmetic GuardedCantorRecognition SmallFactorTreePrice
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem chargeOfSplit {a : ℕ} (d : Divisor a) :
    charge d.val+charge (a/d.val)≤charge a-1 := by
  obtain ⟨small,_,eq⟩ := divideFacts d
  have h := chargeProduct d.property.1 small
  rw [eq] at h
  omega

theorem chargeOfPower {a : ℕ} (w : Power a) : charge w.base≤charge a-1 := by
  have baseDiv : w.base∣a := (dvd_pow_self w.base (by have := w.exponent_ge; omega : w.exponent≠0)).trans (dvd_of_eq w.eqn)
  have h := chargeOfSplit (a:=a) ⟨w.base,⟨w.base_ge,w.base_lt,baseDiv⟩⟩
  exact (Nat.le_add_right _ _).trans h

def fails {B y L h a : ℕ} (p : 0<a) (le : a≤B) (bits : Coins B y L h) : Prop :=
  ¬SmallPart.safe y (run B y L h a p le bits)

private theorem sameCard (T : Type*) (i j : Fintype T) : @Fintype.card T i=@Fintype.card T j := by
  rw [Subsingleton.elim i j]

private theorem countZero {T : Type*} [Fintype T] (P : T→Prop) (no : ∀t,¬P t) : count P=0 := by
  unfold count
  exact card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun t h=>no t (mem_filter.mp h).2))

theorem runPrice {B y L s : ℕ}
    (branch : ∀ (a : ℕ) (p : 0<a),s*count (fun g : Blocks a y L => badStop y (next a y L p g))≤
      Fintype.card (Blocks a y L)) :
    ∀(h a : ℕ)(p : 0<a)(le : a≤B),a≤h →
      s*count (fails (y:=y) (L:=L) (h:=h) p le)≤charge a*Fintype.card (Coins B y L h) := by
  classical
  intro h
  induction h with
  | zero => intro a p le cap; omega
  | succ h ih =>
    intro a p le cap
    by_cases a1 : a=1
    · subst a
      have ok : ∀ bits : Coins B y L (h+1),¬fails (y:=y) (L:=L) (h:=h+1) p le bits := by
        intro ⟨_,_,_⟩
        simp [fails,run,next,prepare,SmallPart.safe]
      rw [countZero _ ok,mul_zero]; exact Nat.zero_le _
    have apos : 1<a := by omega
    let T := Coins B y L h
    let i : Fin (B+1) := ⟨a,Nat.lt_succ_of_le le⟩
    let observed (g : Local B y L) := next a y L p (g i)
    let bad (g : Local B y L) := badStop y (observed g)
    let event (g : Local B y L) (t : T×T) := fails (y:=y) (L:=L) (h:=h+1) p le (g,t)
    have one : s*count bad ≤ Fintype.card (Local B y L) := by
      have z := MainInternalFreshTape.coordinatePrice (A:=fun (k : Fin (B+1)) => Blocks k.val y L) i s (fun x => badStop y (next a y L p x)) (branch a p)
      convert z using 1
      · congr 1
        unfold count
        congr 1
        ext t
        simp only [mem_filter,mem_univ,true_and,bad,observed]
      · exact sameCard _ _ _
    have each (g : Local B y L) :
        s*count (event g)≤(charge a-1+(if bad g then s else 0))*Fintype.card (T×T) := by
      cases e : next a y L p (g ⟨a,Nat.lt_succ_of_le le⟩) with
      | one eq => exact (a1 eq).elim
      | prime hp =>
        have no : ∀t,event g t ↔ False := by
          intro ⟨l,r⟩
          simp only [event,fails,run,e,SmallPart.safe,not_true_eq_false]
        rw [countZero _ (fun x => fun hx => (no x).mp hx),mul_zero]; exact Nat.zero_le _
      | exhausted gt =>
        by_cases rough : SmallPart.Rough y a
        · have no : ∀t,event g t ↔ False := by
            intro ⟨l,r⟩
            simp only [event,fails,run,e,SmallPart.safe,rough,not_true_eq_false]
          rw [countZero _ (fun x => fun hx => (no x).mp hx),mul_zero]; exact Nat.zero_le _
        · have b : bad g := by simpa only [bad,observed,i,e,badStop] using rough
          rw [if_pos b]
          exact (Nat.mul_le_mul_left s (Finset.card_le_univ _)).trans
            (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      | divide d =>
        have fd := divideFacts d
        let p₁ : 0<d.val := (Nat.zero_lt_one.trans d.property.1)
        let p₂ : 0<a/d.val := (Nat.zero_lt_one.trans fd.1)
        let l₁ := d.property.2.1.le.trans le
        let l₂ := fd.2.1.le.trans le
        let left := fails (y:=y) (L:=L) (h:=h) p₁ l₁
        let right := fails (y:=y) (L:=L) (h:=h) p₂ l₂
        have eq : event g=(fun t : T×T => left t.1 ∨ right t.2) := by
          funext ⟨l,r⟩
          apply propext
          simp only [event,fails,run,e,joinedSafe,not_and_or,left,right]
        have aprice := ih d.val p₁ l₁ (by have := d.property.2.1; omega)
        have bprice := ih (a/d.val) p₂ l₂ (by omega)
        rw [eq]
        have result := prodOr left right s _ _ aprice bprice
        exact result.trans (Nat.mul_le_mul_right _ ((chargeOfSplit d).trans (Nat.le_add_right _ _)))
      | compress w =>
        let p₁ := (Nat.zero_lt_one.trans w.base_ge)
        let l₁ := w.base_lt.le.trans le
        let left := fails (y:=y) (L:=L) (h:=h) p₁ l₁
        let right := fun _ : T => False
        have eq : event g=(fun t : T×T => left t.1 ∨ right t.2) := by
          funext ⟨l,r⟩
          apply propext
          simp only [event,fails,run,e,poweredSafe,left,right,or_false]
        have aprice := ih w.base p₁ l₁ (by have := w.base_lt; omega)
        have bprice : s*count right≤0*Fintype.card T := by simp [right,count]
        have result := prodOr left right s _ _ aprice bprice
        rw [Nat.add_zero] at result
        rw [eq]
        exact result.trans (Nat.mul_le_mul_right _ ((chargeOfPower w).trans (Nat.le_add_right _ _)))
    have final := terminalDebit event bad s (charge a-1) one each
    rw [Nat.sub_add_cancel (chargePositive apos)] at final
    exact final

theorem allInputs (rh : RiemannHypothesis) (lpp : PublishedFibres) :
    ∀ᶠ y : ℕ in atTop,∀(B a L : ℕ)(pos : 0<a)(le : a≤B),
    2^(128*L)*count (fails (y:=y) (L:=L) (h:=B) pos le)≤
      2*a.size*Fintype.card (Coins B y L B) := by
  filter_upwards [returnedDyadic rh lpp] with y branch
  intro B a L pos le
  exact (runPrice (fun a p => branch a L p) B a pos le le).trans
    (Nat.mul_le_mul_right _ (chargeBits pos))

end SmallFactorTreeGuarantee
#print axioms SmallFactorTreeGuarantee.allInputs
