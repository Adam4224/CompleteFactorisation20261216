module

public import BitYSparseEntered

@[expose] public section

/-! Success properties for individual reached report cursors.
The same product bound handles empty reports, uncompleted trees,
including exhausted leaves, and every accepted partially factored list. -/
namespace BitYSparse
open SmallFactorStreamedTrials (Input ret thenRead transform)
open FifthPrintedGateWiring (Report)
open BitScreenArithmeticGenusPrefix (Trial)
open BitPrivateReportInput (rational combined internal emit empty)
open MainPrivateScreenReports (natPrime)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

def Yields {α : Type} (p : Input α) (P : α→Prop) : Prop :=
  ∀ x w t,p w=some (x,t) → P x

namespace Yields
variable {α β : Type} {p : Input α} {P : α→Prop} {Q : β→Prop}

theorem any (p : Input α) : Yields p (fun _=>True) := fun _ _ _ _=>trivial

theorem pure {x : α} (h : P x) : Yields (ret x) P := by
  rintro y w t eq
  cases Option.some.inj eq
  exact h

theorem bind {f : α→Input β} (hp : Yields p P) (hf : ∀ x,P x → Yields (f x) Q) :
    Yields (thenRead p f) Q := by
  intro y w t eq
  unfold thenRead at eq
  rcases hit : p w with _|⟨x,u⟩
  · simp [hit] at eq
  rw [hit] at eq
  exact hf x (hp x w u hit) y u t eq

theorem map {f : α→β} (hp : Yields p P) (hf : ∀ x,P x → Q (f x)) :
    Yields (transform p f) Q := hp.bind fun x h=>pure (hf x h)

theorem mono {S : α→Prop} (hp : Yields p P) (hs : ∀ x,P x → S x) :
    Yields p S := fun x w t e=>hs x (hp x w t e)

end Yields

def GoodReport (b : ℕ) (r : Report) : Prop := FactorRoom b r.factors

theorem empty_report {b : ℕ} (bp : 0<b) (x y : ℕ) : GoodReport b (empty x y) := by
  change FactorRoom b []
  exact ⟨by simp,show 1<2^b from one_lt_pow₀ (by decide) bp.ne'⟩

theorem extracted {b x : ℕ} (small : x<2^b) (target : ℕ) (t : SmallPart.Tree x) :
    FactorRoom b (SmallPart.extract target t).1 := by
  obtain ⟨valid,product⟩ := SmallPart.extractSound target t
  constructor
  · intro pe mem
    obtain ⟨hp,_,positive⟩ := valid pe mem
    exact ⟨natPrime hp,positive⟩
  · exact (Nat.le_mul_of_pos_right _ (MainPrivateScreenReports.extractPositive target t)).trans_lt
      (product.trans_lt small)

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)

theorem report_limit {N b : ℕ} (big : 3*N.size < b) : N^3 < 2^b :=
  Nat.size_le.mp ((cube_size _).trans big.le)

theorem rational_ok (N target x b : ℕ) (big : 3*N.size < b) :
    Yields (rational rh grh genus N target x) (GoodReport b) := by
  unfold rational
  split
  · rename_i small
    refine Yields.map (Yields.any _) ?_
    intro t _
    exact extracted (small.2.trans_lt (report_limit big)) target t
  · exact Yields.pure (empty_report (by omega) _ _)

theorem combined_ok (N base target x b : ℕ) (big : 3*N.size < b) :
    Yields (combined rh grh genus N base target x) (GoodReport b) := by
  unfold combined
  split
  · rename_i small
    refine Yields.map (Yields.any _) ?_
    intro t _
    exact extracted (small.2.trans_lt (report_limit big)) target t
  · exact Yields.pure (empty_report (by omega) _ _)

theorem internal_ok (N lower upper i : ℕ) (high : Bool) (x b : ℕ) (big : 3*N.size < b) :
    Yields (internal rh grh genus N lower upper i high x) (GoodReport b) := by
  unfold internal
  split
  · split
    · exact combined_ok _ _ _ _ _ _ _ _ big
    · exact rational_ok _ _ _ _ _ _ _ big
  · exact Yields.pure (empty_report (by omega) _ _)

theorem auxiliary_ok (fee N target x b : ℕ) (big : 3*N.size < b) :
    Yields (BitAuxiliaryPaidDrive.cursor (BitAuxiliaryPaidReport.report rh grh fee N target x))
      (GoodReport b) := by
  intro r w t hit
  simp only [BitAuxiliaryPaidDrive.cursor,BitAuxiliaryPaidReport.report] at hit
  split at hit
  · rename_i small
    obtain ⟨⟨tree,tail⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    change FactorRoom b (BitAuxiliaryPaidReport.factors target tree)
    rw [BitAuxiliaryPaidReport.factors_value]
    exact extracted (small.2.trans_lt (report_limit big)) target tree
  · cases Option.some.inj hit
    exact empty_report (by omega) _ _

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.internal_ok
set_option linter.hashCommand false in
#print axioms BitYSparse.auxiliary_ok
