module

public import BitYPrivateExtract

@[expose] public section

/-! Uniform relation for mounting the exact indexed extraction pass. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Tree Factors extract)

def extractCode : T := .lam (.lam (.lam (.app (.mk (.literal extractBody) (index 2)) .arg)))

abbrev RFactors : Rel Factors := RL (RP RN RN)

abbrev ExtractRel : Rel ((y a : ℕ) → Tree a → Factors × ℕ) :=
  Arrow RN (fun _ => Arrow RN (fun a => Arrow (RT a) (fun _ => RP RFactors RN)))

theorem factors_repr (v : Factors) : RFactors v (factorsTree v) := by
  induction v with
  | nil => rfl
  | cons p tail ih => exact ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,ih⟩

theorem extract_rule (ρ : T) : Realizes ExtractRel extract extractCode ρ := by
  unfold ExtractRel extractCode
  apply Realizes.lam
  rintro y _ rfl
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro t _ rfl
  exact ⟨_,.app (.mk .literal (lookup_frame 2 _ rfl)) .arg (extract_counted y t).value,
    _,_,rfl,factors_repr _,rfl⟩

end BitYPrivate
