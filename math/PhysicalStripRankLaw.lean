module

public import PhysicalStripRank
public import FifthOwnRawSearch
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-! Astra 6.2. The geometric unranking and the proof-side numbering
induce exactly the same finite fair-rank law. The permutation fixes
every rejected padding rank. -/
noncomputable section
namespace PhysicalStripRankLaw

open Finset FifthIncoming
open FifthChildRationalPopulation (rawBox rankSpace rankSpaceBounds)
open FifthOwnRawSearch (ranks)
open PhysicalStripRank (decode numbering)
open scoped Classical
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

private theorem fits (T : ℕ) : T≤rankSpace T := by
  by_cases t : 0<T
  · exact (rankSpaceBounds t).1
  · have e : T=0 := by omega
    rw [e]
    exact Nat.zero_le _

private def occupied (T : ℕ) : {i : Fin (rankSpace T) // i.val<T} ≃ Fin T where
  toFun i := ⟨i.val.val,i.prop⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le (fits T)⟩,i.isLt⟩
  left_inv _i := Subtype.ext (Fin.ext rfl)
  right_inv _i := Fin.ext rfl

theorem permutation {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V) :
    let D:=rawBox q M V Q r s
    ∃ e : Equiv.Perm (Fin (rankSpace D.card)),
      (∀ i,ranks D (e i)=decode q M V Q r s.val i.val) ∧
      ∀i,D.card≤ i.val→e i=i := by
  intro D
  let A:=occupied D.card
  let permSmall : Equiv.Perm (Fin D.card) := (numbering s qp hq hr fit).trans D.equivFin
  let localPerm : Equiv.Perm {i : Fin (rankSpace D.card) // i.val<D.card} :=
    (A.trans permSmall).trans A.symm
  let perm := Equiv.Perm.ofSubtype localPerm
  refine ⟨perm,?_,?_⟩
  · intro i
    by_cases h : i.val<D.card
    · let j : Fin D.card:=⟨i.val,h⟩
      let k := D.equivFin (numbering s qp hq hr fit j)
      have eq : (perm i).val=k.val :=
        congrArg Fin.val (Equiv.Perm.ofSubtype_apply_of_mem localPerm h)
      have valid : (perm i).val<D.card := eq.symm ▸ k.isLt
      have ek : (⟨(perm i).val,valid⟩ : Fin D.card)=k := Fin.ext eq
      unfold ranks decode
      rw [dif_pos valid,ek,PhysicalStripRank.fullCount s qp hq hr fit]
      change some (D.equivFin.symm k).val=if i.val<D.card then some _ else none
      rw [if_pos h]
      simp only [k,Equiv.symm_apply_apply,PhysicalStripRank.numbering_point,j]
    · have same : perm i=i := Equiv.Perm.ofSubtype_apply_of_not_mem localPerm h
      unfold ranks decode
      rw [same,dif_neg h,PhysicalStripRank.fullCount s qp hq hr fit]
      exact (if_neg h).symm
  · intro i h
    exact Equiv.Perm.ofSubtype_apply_of_not_mem localPerm (not_lt.mpr h)

/-- A trace-dependent test on the selected point and any other fresh
coordinate receives the same cardinality under the physical decoder. -/
theorem joint {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q) (hq : Q∈fieldPrimes M)
    (hr : r∈offsets M) (fit : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V)
    {B : Type*} (P : Option (ℕ×ℕ)→B→Prop) :
    let D:=rawBox q M V Q r s
    Nat.card {i : Fin (rankSpace D.card)×B // P (decode q M V Q r s.val i.1.val) i.2} =
      Nat.card {i : Fin (rankSpace D.card)×B // P (ranks D i.1) i.2} := by
  intro D
  obtain ⟨e,equal,_⟩:=permutation s qp hq hr fit
  exact Nat.card_congr ((Equiv.prodCongr e (Equiv.refl B)).subtypeEquiv (fun x=>by
    change P (decode q M V Q r s.val x.1.val) x.2 ↔ P (ranks D (e x.1)) x.2
    rw [equal]))

end PhysicalStripRankLaw
set_option linter.hashCommand false in
#print axioms PhysicalStripRankLaw.permutation
set_option linter.hashCommand false in
#print axioms PhysicalStripRankLaw.joint
