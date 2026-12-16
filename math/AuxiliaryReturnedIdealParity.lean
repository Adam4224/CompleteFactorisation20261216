module

public import AuxiliaryReturnedFactors

@[expose] public section

/-! Astra 6.2. The actual returned auxiliary word cancels good
above-base prime-ideal slopes, with the true numerical norm columns. -/
noncomputable section
namespace AuxiliaryReturnedIdealParity
open Finset AuxiliaryExecutedFrame AuxiliaryExecutedTree AuxiliaryPrintedFieldSupply AuxiliaryPrintedProfile
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word Atom)
open MainWordIdealParity
open FifthSourceIncidence (pointSlope)
open FifthChildRationalPopulation (rawBox)
open FifthSourcePublicRow (publicColumn columnsOfReturned numericalColumn_eq)
open AuxiliaryReturnedFactors (restored restoredCons)
open scoped Classical
set_option maxRecDepth 17500
set_option maxHeartbeats 4600000

def boundary (q : ℕ) (t : ZMod q) (p : ℕ) (s : ZMod p) : ZMod 2 :=
  if q=p ∧ (t.val:ZMod p)=s then 1 else 0

private theorem boundarySlope (q p : ℕ) (v : FieldIncidences.Point) (s : ZMod p)
    (prime : p.Prime) : boundary q (pointSlope q v) p s =
      if q=p ∧ pointSlope p v=s then 1 else 0 := by
  by_cases h : q=p
  · subst q
    letI : NeZero p := ⟨prime.ne_zero⟩
    simp only [boundary,ZMod.natCast_zmod_val]
  · simp only [boundary,h,false_and,if_false]

private theorem rawBoundary {q p M V Q r : ℕ} {t : ZMod q} {v : FieldIncidences.Point}
    (hv : v∈rawBox q M V Q r t) (prime : p.Prime) (s : ZMod p) :
    (if q=p ∧ pointSlope p v=s then 1 else (0:ZMod 2))=boundary q t p s := by
  by_cases h : q=p
  · subst q
    letI : NeZero p := ⟨prime.ne_zero⟩
    obtain ⟨_,_,_,_,phase,nd⟩ := mem_filter.mp hv
    have u : IsUnit (v.2:ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((prime.coprime_iff_not_dvd.mpr nd).symm)
    have eq : pointSlope p v=t := by
      unfold pointSlope
      rw [phase,mul_assoc,ZMod.mul_inv_of_unit _ u,mul_one]
    simp only [boundary,ZMod.natCast_zmod_val,eq]
  · simp only [boundary,h,false_and,if_false]

private theorem headParts (q p : ℕ) (t : ZMod q) (v : FieldIncidences.Point) (s : ZMod p)
    (rat fs : SmallPart.Factors) :
    atom (restored (.internal q t) ⟨q,v,rat,fs⟩) p s =
      (if q=p ∧ pointSlope p v=s then 1 else 0)+
        (if pointSlope p v=s then (MainInternalRecognizedSearch.ledgerExponent p fs:ZMod 2) else 0) := by
  by_cases eq : q=p <;> by_cases same : pointSlope p v=s <;>
    simp [restored,atom,MainInternalRecognizedSearch.ledgerExponent,eq,same]

private theorem wordCons (a : Atom) (tail : Word) (p : ℕ) (s : ZMod p) :
    word (a::tail) p s=atom a p s+word tail p s := by
  simp only [word,List.map_cons,List.sum_cons]

theorem internal {N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (prime : p.Prime) (hi : baseCap N<p) (good : ¬(p:ℤ)∣bad) (s : ZMod p) :
    ∀(rows : List Row) (k : Key N) (bits : FamilyTape N Q r rows) (W : Word),
    runInternal N Q r F bad rows k bits=.row W → word W p s=boundary k.1.val k.2 p s := by
  intro rows
  induction rows with
  | nil =>
    intro k bits W returned
    simp only [runInternal] at returned <;> cases returned
  | cons R rows ih =>
    intro k bits W returned
    by_cases cap : k.1.val≤parentCap R N
    · by_cases carry : k.1.val≤childCap R N
      · rw [pass F bad R rows k bits cap carry] at returned
        exact ih k bits.1 W returned
      · rw [active F bad R rows k bits cap (Nat.lt_of_not_ge carry)] at returned
        let m := pointMode k
        let go := descend N Q r F bad rows
        obtain ⟨v,rat,alg,ws,hv,_,_,_,shape,trace⟩ :=
          AuxiliaryReturnedTrace.frame R m Q r (searchDomain N Q r R m) F bad go (bits.2 k) W returned
        have child : List.Forall₂ (fun q w=>word w p s=if q=p ∧ pointSlope p v=s then 1 else 0)
            (ordered (baseCap N) bad alg) ws := by
          refine List.Forall₂.imp ?_ trace
          intro q w existsRet
          obtain ⟨tape,out⟩ := existsRet
          dsimp only [go,descend] at out
          split at out
          · exact (ih _ tape w out).trans (boundarySlope q p v s prime)
          · cases out
        rw [shape,restoredCons,wordCons]
        have h : atom (restored m ⟨m.prime,v,rat,alg⟩) p s =
            atom (restored (.internal k.1.val k.2) ⟨k.1.val,v,rat,alg⟩) p s := rfl
        rw [h,headParts,add_assoc,cancelChildren _ _ _ _ _ _ hi good ws child,add_zero]
        exact rawBoundary hv prime s
    · simp only [runInternal,if_neg cap] at returned <;> cases returned

theorem sourceParity {N n Q r p tag : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (prime : p.Prime) (hi : baseCap N<p) (good : ¬(p:ℤ)∣bad) (s : ZMod p)
    (bits : SourceTape N Q r tag) (W : Word)
    (returned : AuxiliaryExecutedTree.source N Q r tag F bad bits=.row W) :
    word W p s=0 := by
  by_cases guard : tag.Prime ∧ baseCap N<tag ∧ tag≤parentCap first N
  · rw [sourceEq F bad bits guard.1 guard.2.1 guard.2.2] at returned
    let m := Mode.source tag
    let go := descend N Q r F bad rest
    obtain ⟨v,rat,alg,ws,_,_,_,_,shape,trace⟩ :=
      AuxiliaryReturnedTrace.frame first m Q r (searchDomain N Q r first m) F bad go bits W returned
    have child : List.Forall₂ (fun q w=>word w p s=if q=p ∧ pointSlope p v=s then 1 else 0)
        (ordered (baseCap N) bad alg) ws := by
      refine List.Forall₂.imp ?_ trace
      intro q w existsRet
      obtain ⟨tape,out⟩ := existsRet
      dsimp only [go,descend] at out
      split at out
      · exact (internal F bad prime hi good s rest _ tape w out).trans (boundarySlope q p v s prime)
      · cases out
    rw [shape,restoredCons,wordCons]
    have h : atom (restored m ⟨m.prime,v,rat,alg⟩) p s =
        if pointSlope p v=s then (MainInternalRecognizedSearch.ledgerExponent p alg:ZMod 2) else 0 := by
      dsimp only [m,Mode.prime,restored,atom]
    rw [h]
    exact cancelChildren _ _ _ _ _ _ hi good ws child
  · simp only [AuxiliaryExecutedTree.source,if_neg guard] at returned <;> cases returned

theorem sourceColumns {N n Q r tag : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape N Q r tag) (W : Word)
    (ret : AuxiliaryExecutedTree.source N Q r tag F bad bits=.row W) (lead : F (Fin.last n)∣bad) :
    ∀p : ℕ,p.Prime → baseCap N<p → ¬(p:ℤ)∣bad →
      (∀s : ZMod p,publicColumn F W p s=0) ∧
      (W.map (fun a=>((FieldIncidences.norm F a.point).factorization p:ZMod 2))).sum=0 := by
  have exacts := (AuxiliaryReturnedFactors.sourceValid F bad bits W ret).1
  have known : ∀a∈W,MainReturnedNormFactors.ValidNorm F a := fun a ha=>(exacts a ha).1
  intro p prime high good
  exact columnsOfReturned F W bad prime good lead known
    (fun s=>(numericalColumn_eq F W p s known).trans (sourceParity F bad prime high good s bits W ret))

end AuxiliaryReturnedIdealParity
#print axioms AuxiliaryReturnedIdealParity.internal
#print axioms AuxiliaryReturnedIdealParity.sourceParity
#print axioms AuxiliaryReturnedIdealParity.sourceColumns
