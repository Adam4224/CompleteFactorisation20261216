module

public import AuxiliaryReturnedFactors

@[expose] public section

/-! Astra 6.2. The actual auxiliary pivot word uses the same Word as
the retained private transcript and evaluates to one at the public
root, with its exact positive tag in the recorded divisor list. -/
noncomputable section
namespace AuxiliaryReturnedProduct
open Finset FifthRationalLedger AuxiliaryReturnedFactors AuxiliaryExecutedTree AuxiliaryPrintedProfile
open FifthSignedSourceWord (sourceResidue)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open MainReturnedNormFactors (ValidNorm)
open scoped Classical
set_option maxRecDepth 15500
set_option maxHeartbeats 3200000

private theorem atomProduct {N Q r B : ℕ} [NeZero N] (a : Atom) (checked : ValidRational B Q r a)
    (qUnit : IsUnit (Q:ZMod N)) (rough : ∀p : ℕ,p.Prime → p≤B → ¬p∣N) :
    IsUnit (evalAtom N Q r a) ∧ evalCorrection N Q a*evalAtom N Q r a=1 := by
  let u := SmallPart.value a.rational
  have positive := checked.1
  change 0<r*a.point.2-Q*a.point.1 at positive
  have order : Q*a.point.1≤r*a.point.2 := by omega
  have eq : Q*a.point.1+1*u=r*a.point.2 := by
    dsimp only [u]
    rw [one_mul,checked.2.2]
    exact Nat.add_sub_of_le order
  have sm : SmoothIntervals.smooth B u := by
    dsimp only [u]
    rw [checked.2.2]
    exact FifthPrintedGateWiring.acceptsSmooth checked
  have uc : u.Coprime N := PublicAnchorGuards.coprime_of_smooth_rough _ _ _
    (fun p prime dvd=>Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm p prime dvd))
    (fun p prime dvd=>lt_of_not_ge (fun cap=>rough p prime cap dvd))
  simpa only [evalAtom,evalCorrection,Nat.cast_one] using
    sourceResidue a.point eq qUnit ((ZMod.isUnit_iff_coprime u N).mpr uc)
      (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1:ZMod N)))

theorem source {N n Q r p : ℕ} [NeZero N] (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape N Q r p) (W : Word)
    (qUnit : IsUnit (Q:ZMod N))
    (rough : ∀q : ℕ,q.Prime → q≤parentCap AuxiliaryPrintedFieldSupply.first N → ¬q∣N)
    (ret : AuxiliaryExecutedTree.source N Q r p F bad bits=.row W) :
    (∀a∈W,IsUnit (evalAtom N Q r a)) ∧ rationalValue N Q W*fieldValue N Q r W=1 ∧
    ((W.map Atom.rational).flatten.filter (fun pe=>AuxiliaryExecutedFrame.baseCap N<pe.1))=[(p,1)] ∧
    ∀a∈W,ValidNorm F a := by
  obtain ⟨verified,tag⟩ := sourceValid F bad bits W ret
  have point (a : Atom) (mem : a∈W) := atomProduct a (verified a mem).2 qUnit rough
  refine ⟨fun a h=>(point a h).1,?_,tag,fun a h=>(verified a h).1⟩
  calc
    _ = (W.map (fun a=>evalCorrection N Q a*evalAtom N Q r a)).prod := by
      rw [List.prod_map_mul]
      rfl
    _ = 1 := by
      have each (w : Word) (h : ∀a∈w,evalCorrection N Q a*evalAtom N Q r a=1) :
          (w.map (fun a=>evalCorrection N Q a*evalAtom N Q r a)).prod=1 := by
        induction w with
        | nil => rfl
        | cons a tail ih =>
          rw [List.map_cons,List.prod_cons,h a (List.mem_cons_self),one_mul]
          exact ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
      exact each W (fun a h=>(point a h).2)

end AuxiliaryReturnedProduct
#print axioms AuxiliaryReturnedProduct.source
