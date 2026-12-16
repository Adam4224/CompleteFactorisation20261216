module

public import BitYPreResultant

@[expose] public section

/-! The eight residue inputs to genus-two setup and the finite dense
polynomials constructed from them. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible
open BitCantorDenseCoefficients (Dense coeff)
open BitCantorDenseSetup (rawU rawV rawF)
open GenusTwoCompositeDraw (Tape)

structure TapeInput where
  n : ℕ
  big : 1<n
  x : Tape n

def TapeInput.tree (s : TapeInput) : T := .pair (num s.n) (denseTree (List.ofFn s.x))
def TapeInput.width (s : TapeInput) : ℕ := s.n.size

theorem TapeInput.modulus : Modulus TapeInput.tree TapeInput.width TapeInput.n :=
  ⟨TapeInput.big,⟨Small.scale,Fast.input.left⟩⟩

theorem TapeInput.vector : Vector TapeInput.tree TapeInput.width TapeInput.n (fun s => List.ofFn s.x) :=
  ⟨⟨8,fun s => by simp⟩,Fast.input.right⟩

theorem TapeInput.inp (i : Fin 8) : Coeff TapeInput.tree TapeInput.width TapeInput.n (fun s => s.x i) := by
  refine ⟨(Vector.coeff_at TapeInput.modulus TapeInput.vector i.val).fast.output_eq (fun s => ?_)⟩
  apply congrArg (residue s.n)
  have lt : i.val < (List.ofFn s.x).length := by simpa only [List.length_ofFn] using i.isLt
  rw [coeff,List.getD_eq_getElem _ _ lt,List.getElem_ofFn]

theorem TapeInput.u : Vector TapeInput.tree TapeInput.width TapeInput.n (fun s => rawU s.x) := by
  let m := TapeInput.modulus
  have monomial := Vector.cons (Coeff.zero m) (Vector.cons (Coeff.zero m) (Vector.cons (Coeff.one m) Vector.nil))
  have raw := Vector.ofFn 2 (fun i (s : TapeInput) => GuardedCantorSetup.uCoeff s.x i) (fun i => TapeInput.inp ⟨i,by omega⟩)
  exact Vector.add m monomial raw

theorem TapeInput.v : Vector TapeInput.tree TapeInput.width TapeInput.n (fun s => rawV s.x) :=
  Vector.ofFn 2 (fun i (s : TapeInput) => GuardedCantorSetup.vCoeff s.x i) (fun i => TapeInput.inp ⟨i+2,by omega⟩)

theorem TapeInput.f : Vector TapeInput.tree TapeInput.width TapeInput.n (fun s => rawF s.x) := by
  let m := TapeInput.modulus
  have h := Vector.ofFn 4 (fun i (s : TapeInput) => GuardedCantorSetup.hCoeff s.x i) (fun i => TapeInput.inp ⟨i+4,by omega⟩)
  have v2 := Vector.mul m (Vector.mul m (Vector.cons (Coeff.one m) Vector.nil) TapeInput.v) TapeInput.v
  exact Vector.add m (Vector.mul m TapeInput.u h) v2

theorem TapeInput.lead : Coeff TapeInput.tree TapeInput.width TapeInput.n (fun s => GuardedCantorSetup.lead s.x) :=
  TapeInput.inp 7

theorem TapeInput.scalars :
    Coeff TapeInput.tree TapeInput.width TapeInput.n (fun s =>
      (GuardedCantorSetup.lead s.x)⁻¹ * BitCantorDenseSetup.resultant 5 4 (rawF s.x) (BitCantorDenseSetup.derivative (rawF s.x))) ∧
    Coeff TapeInput.tree TapeInput.width TapeInput.n (fun s =>
      - BitCantorDenseSetup.resultant 2 1 (rawU s.x) (BitCantorDenseSetup.derivative (rawU s.x))) ∧
    Coeff TapeInput.tree TapeInput.width TapeInput.n (fun s =>
      BitCantorDenseSetup.resultant 2 5 (rawU s.x) (rawF s.x)) := by
  let m := TapeInput.modulus
  have f := TapeInput.f
  have u := TapeInput.u
  exact ⟨Coeff.mul m (Coeff.inv m TapeInput.lead) (resultant_fast m 5 4 (f.coeff_at m) (derivative_coeff_fast m f)),
    Coeff.neg m (resultant_fast m 2 1 (u.coeff_at m) (derivative_coeff_fast m u)),
    resultant_fast m 2 5 (u.coeff_at m) (f.coeff_at m)⟩

end BitYPre
