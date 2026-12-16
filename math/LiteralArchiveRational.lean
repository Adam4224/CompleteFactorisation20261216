module

public import LiteralArchiveProducts
public import LiteralPublicRationalEval
public import NativeMixedPrepared

@[expose] public section

/-! Astra 6.2. On an actual guarded archive every emitted rational key is
a unit, even when its aggregate exponent vanishes. -/
namespace LiteralArchiveRational
open LiteralArchiveSelection LiteralArchiveProducts LiteralPublicRationalEval
open NativeMixedLedger NativeFixedLedger NativeMixedPrepared Finset
open PrintedPublicMatrixLayout FifthSignedSourceWord PublicDependencyLedger
open scoped Classical BigOperators
set_option maxHeartbeats 5800000
set_option maxRecDepth 18000

variable {N raw k : ℕ} [NeZero N] [Nontrivial (ZMod N)]
variable (A : Archive raw k) (F : Family N k) (val : Fin raw→ZMod N)
variable (pu : (A.privateRows.map Prod.fst).Nodup)
variable (au : (A.pivotRows.map (Prod.fst ∘ Prod.fst)).Nodup)

theorem entries_unit (G : Family.Guards F) (j : FieldSlot k) (rs : PrivateWordProduct.Records)
    (rough : ∀ w∈rs, ∀ a∈w.2, ∀ pe∈a.rational, pe.1.Prime ∧ ¬pe.1∣N)
    (b : RationalKey×ℤ) (hb : b∈NativePhysicalExponents.entries (slotID j) rs) :
    F.keyResidue b.1=(F.keyValue b.1:ZMod N) := by
  induction rs with
  | nil => change b∈[] at hb; simp at hb
  | cons w ws ih =>
    change b∈_++NativePhysicalExponents.entries (slotID j) ws at hb
    rcases List.mem_append.mp hb with front|later
    · obtain ⟨l,hl,hit⟩ := List.mem_flatten.mp front
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
      simp only [FifthSignedSourceWord.correction,List.mem_cons] at hc
      rcases hc with rfl|rfl|mem
      · exact F.sign_value.symm
      · change (F.denominator (slotID j):ZMod N)=_
        rw [F.denominator_slot j]
        exact (F.denominator_value j (G.denominators j)).symm
      · obtain ⟨pe,hpe,e⟩ := List.mem_map.mp mem
        rw [←e]
        exact (F.prime_value pe.1 (rough w (List.mem_cons_self) a ha pe hpe).1
          (rough w (List.mem_cons_self) a ha pe hpe).2).symm
    · exact ih (fun w hw=>rough w (List.mem_cons_of_mem _ hw)) later

theorem native (G : Family.Guards F)
    (data : ∀ r, NativeMixedPrepared.Archive.RowData A F r (A.target val r))
    (keep : A.Row→Bool) (ok : (fixed A F val pu au).check (selected A pu au keep)=true) :
    LiteralPublicRationalEval.run F.keyResidue (rationalTerms A keep)=.row
      (((∏ b∈(fixed A F val pu au).base,(fixed A F val pu au).rat b^
        ((∑ r∈selected A pu au keep,(fixed A F val pu au).er r b)/2):(ZMod N)ˣ):ZMod N)) := by
  let D := fixed A F val pu au
  let S := selected A pu au keep
  have covers : (exponentVector (rationalTerms A keep)).support ⊆ D.base := by
    intro b hb
    by_contra no
    rw [Finsupp.mem_support_iff,rational_terms] at hb
    apply hb
    apply Finset.sum_eq_zero
    intro r _
    apply Finsupp.notMem_support_iff.mp
    exact fun h=>no (A.rational_covers r h)
  have unit (b : RationalKey×ℤ) (hb : b∈rationalTerms A keep) :
      F.keyResidue b.1=(F.keyValue b.1:ZMod N) := by
    obtain ⟨r,_,has⟩ := List.mem_flatMap.mp hb
    exact entries_unit F G _ _ (data r).rough b has
  have parity (b : RationalKey) : Even (exponentVector (rationalTerms A keep) b) := by
    by_cases bmem : b∈D.base
    · rw [rational_exp A F val pu au keep b]
      exact SelectedColumnParity.rational S _ ((D.selected S ok).2 _ (D.rationalKey bmem))
    · have no : b∉(exponentVector (rationalTerms A keep)).support := fun h=>bmem (covers h)
      rw [Finsupp.notMem_support_iff.mp no]
      exact ⟨0,rfl⟩
  rw [run_exact _ F.keyValue _ unit parity D.base covers]
  simp only [rational_exp A F val pu au keep]
  rfl

end LiteralArchiveRational
set_option linter.hashCommand false in
#print axioms LiteralArchiveRational.native
