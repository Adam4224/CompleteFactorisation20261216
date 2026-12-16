module

public import PrintedPublicMatrixLayout
public import AuxiliaryReturnedFactors

@[expose] public section

/-! Astra 6.2. The high ordinary-prime block of the signed pivot
corrections is literally an identity matrix over the binary field. -/
noncomputable section
namespace PhysicalPivotIdentity
open MainInternalRequestLoop FifthSignedSourceWord FifthRationalLedger
open AuxiliaryExecutedFrame AuxiliaryExecutedTree
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def debit (q : ℕ) (fs : SmallPart.Factors) : ℤ :=
  (fs.map (fun pe=>if q=pe.1 then -(pe.2:ℤ) else 0)).sum

private theorem oneAtom (field q : ℕ) (a : Atom) :
    exponent (correction field a) (.prime q)=debit q a.rational := by
  unfold exponent correction debit
  have sign : RationalKey.prime q ≠ RationalKey.sign := by intro h; cases h
  have den : RationalKey.prime q ≠ RationalKey.denominator field := by intro h; cases h
  simp only [List.map_cons,List.sum_cons,if_neg sign,if_neg den,zero_add,List.map_map]
  congr 2
  funext pe
  simp only [Function.comp_apply,RationalKey.prime.injEq]

theorem word (field q : ℕ) (W : Word) :
    exponent ((W.map (correction field)).flatten) (.prime q)=debit q ((W.map Atom.rational).flatten) := by
  induction W with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,List.flatten_cons]
    rw [show exponent (correction field a ++ (w.map (correction field)).flatten) (.prime q)=
      exponent (correction field a) (.prime q)+exponent ((w.map (correction field)).flatten) (.prime q) from
        by simp only [exponent,List.map_append,List.sum_append], oneAtom,ih]
    simp only [debit,List.map_append,List.sum_append]

private theorem above (low q : ℕ) (high : low<q) (fs : SmallPart.Factors) :
    debit q (fs.filter (fun v=>low<v.1))=debit q fs := by
  induction fs with
  | nil => rfl
  | cons pe rest ih =>
    by_cases h : low<pe.1
    · simpa [List.filter, h,debit] using congrArg (fun z : ℤ=>(if q=pe.1 then -(pe.2:ℤ) else 0)+z) ih
    · have diff : q≠pe.1 := by rintro rfl;exact h high
      simpa [List.filter,h,debit,diff] using ih

theorem actual {N n p Q r : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) (field : ℕ)
    (bits : SourceTape N Q r p) (W : Word) (ret : source N Q r p F bad bits=.row W) (q : ℕ) (hi : baseCap N<q) :
    ((PrintedPublicMatrixLayout.exponentVector ((W.map (correction field)).flatten) (.prime q):ℤ):ZMod 2)=
      if q=p then 1 else 0 := by
  rw [PrintedPublicMatrixLayout.exponentCoordinate,word,←above (baseCap N) q hi,
    (AuxiliaryReturnedFactors.sourceValid F bad bits W ret).2]
  by_cases h:q=p
  · subst q
    norm_num [debit]
    decide
  · simp [debit,h]
end PhysicalPivotIdentity
