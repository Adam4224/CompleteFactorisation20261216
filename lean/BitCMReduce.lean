module

public import BitGenusCMResidue
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Specialization of integral coordinates, including division by a unit. -/
noncomputable section
namespace BitCMReduce
open BitGenusCM IsLocalRing Polynomial Filter
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
variable {O : ValuationSubring ℂ} {x y : ℂ} {a b : κ O}

def Red (O : ValuationSubring ℂ) (z : ℂ) (c : κ O) : Prop :=
  O.valuation z ≤ 1 ∧ red O z = c

theorem Red.val (h : Red O x a) : O.valuation x ≤ 1 := h.1
theorem Red.eq (h : Red O x a) : red O x = a := h.2
theorem Red.unique (h : Red O x a) (k : Red O x b) : a = b := h.eq.symm.trans k.eq

theorem Red.ofO (x : O) : Red O x (residue O x) :=
  ⟨(O.valuation_le_one_iff _).mpr x.2,reduce x⟩

theorem Red.lift (a : κ O) : ∃ x : ℂ, Red O x a := by
  obtain ⟨x,rfl⟩ := residue_surjective a
  exact ⟨x, ofO x⟩

theorem Red.unit (h : Red O x a) (ne : a ≠ 0) : O.valuation x = 1 :=
  h.1.eq_of_not_lt (fun e => ne (h.2.symm.trans ((red_eq_zero h.1).mpr e)))

theorem Red.ne (h : Red O x a) (ha : a ≠ 0) : x ≠ 0 :=
  fun hx => ha (h.eq.symm.trans (by simp [hx]))

theorem Red.lt (h : Red O x 0) : O.valuation x < 1 := (red_eq_zero h.1).mp h.2

theorem Red.of_lt (h : O.valuation x < 1) : Red O x 0 :=
  ⟨h.le, (red_eq_zero h.le).mpr h⟩

theorem Red.zero (O : ValuationSubring ℂ) : Red O 0 0 := by simpa using ofO (0:O)
theorem Red.one (O : ValuationSubring ℂ) : Red O 1 1 := by simpa using ofO (1:O)
theorem Red.nat (O : ValuationSubring ℂ) (n : ℕ) : Red O n n := ⟨val_nat O n,red_nat O n⟩
theorem Red.two (O : ValuationSubring ℂ) : Red O 2 2 := by simpa using nat O 2
theorem Red.three (O : ValuationSubring ℂ) : Red O 3 3 := by simpa using nat O 3
theorem Red.four (O : ValuationSubring ℂ) : Red O 4 4 := by simpa using nat O 4
theorem Red.eight (O : ValuationSubring ℂ) : Red O 8 8 := by simpa using nat O 8

theorem Red.mul (h : Red O x a) (k : Red O y b) : Red O (x*y) (a*b) :=
  ⟨by rw [map_mul]; exact (mul_le_of_le_one_right zero_le k.1).trans h.1,by rw [red_mul h.1 k.1,h.eq,k.eq]⟩

theorem Red.pow (h : Red O x a) (n : ℕ) : Red O (x^n) (a^n) :=
  ⟨by rw [map_pow]; exact pow_le_one₀ zero_le h.1,by rw [red_pow h.1,h.eq]⟩

theorem Red.add (h : Red O x a) (k : Red O y b) : Red O (x+y) (a+b) :=
  ⟨(O.valuation.map_add _ _).trans (max_le h.1 k.1),by rw [red_add h.1 k.1,h.eq,k.eq]⟩

theorem Red.neg (h : Red O x a) : Red O (-x) (-a) := by
  let u : O := ⟨x,(O.valuation_le_one_iff _).mp h.1⟩
  have e := (ofO u).unique h
  have t := ofO (-u)
  rw [map_neg,e] at t
  exact t

theorem Red.sub (h : Red O x a) (k : Red O y b) : Red O (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Red.div (h : Red O x a) (k : Red O y b) (ne : b ≠ 0) : Red O (x/y) (a/b) := by
  have t : Red O (x/y) (red O (x/y)) :=
    ⟨by rw [map_div₀,k.unit ne,div_one];exact h.val,rfl⟩
  have eq := t.mul k
  rw [div_mul_cancel₀ _ (k.ne ne)] at eq
  exact ⟨t.val,(eq_div_iff ne).mpr (eq.unique h)⟩

theorem Red.eval (h : Red O x a) (P : Polynomial O) :
    Red O ((P.map O.subtype).eval x) ((P.map (residue O)).eval a) := by
  let y : O := ⟨x,(O.valuation_le_one_iff _).mp h.val⟩
  have e := (ofO y).unique h
  have r := ofO (P.eval y)
  rw [← e,eval_map_apply, show x = O.subtype y from rfl,eval_map_apply]
  exact r

theorem cofinite_ne {K : Type} [Field K] {P : Polynomial K} (hp : P ≠ 0) :
    ∀ᶠ x in cofinite, P.eval x ≠ 0 := by
  filter_upwards [P.roots.toFinset.finite_toSet.compl_mem_cofinite] with x hx
  exact fun e => hx (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))

theorem avoid {S : Set ℂ} (hs : S.Finite) (O : ValuationSubring ℂ) :
    ∀ᶠ a in cofinite, ∀ x : ℂ, Red O x a → x ∉ S := by
  filter_upwards [(hs.image (red O)).compl_mem_cofinite] with a ha
  exact fun x hx h => ha ⟨x,h,hx.eq⟩

end BitCMReduce
