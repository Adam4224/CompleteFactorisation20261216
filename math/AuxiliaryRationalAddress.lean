module

public import AuxiliaryRationalCellCap
public import Batteries.Tactic.OpenPrivate
public import AuxiliaryRationalGridException
import all FifthOwnThinGrid

@[expose] public section

/-! Astra 6.2. A single whole-box lower test and a rational grid test at the sampled address. -/
noncomputable section
namespace AuxiliaryRationalAddress
open Finset Real FifthIncoming IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryTaggedPoints AuxiliaryGridMoment AuxiliaryOriginalMoment
open scoped Classical BigOperators
open private box labelExact from FifthOwnThinGrid

def good {q : ℕ} (p y j M V Q : ℕ) (t : ℕ×ZMod q) : Prop :=
  AuxiliaryTaggedPopulation.reference q p y M V/2≤count q p y M V Q t ∧
  AuxiliaryRationalGridException.bad p y j M V Q t=0

theorem supplies {q p y j M V Q : ℕ} (pp : 0<p) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q)
    (hr : t.1∈offsets M) (vp : 0<V) (jp : 0<j) (hit : good p y j M V Q t) :
    let m:=AuxiliaryTaggedPopulation.reference q p y M V
    m/2≤count q p y M V Q t ∧ count q p y M V Q t≤1048578*m ∧
    ∀i∈range j,∀u∈range j,cellSize q p y j M V Q i u t≤1048578*m/(j:ℝ)^2 := by
  intro m
  have cap (i) (hi : i∈range j) (u) (hu : u∈range j) :
      cellSize q p y j M V Q i u t≤1048578*m/(j:ℝ)^2 := by
    by_contra! larger
    have contradiction := hit.2
    rw [AuxiliaryRationalGridException.bad,if_pos ⟨i,hi,u,hu,larger⟩] at contradiction
    norm_num at contradiction
  refine ⟨hit.1,?_,cap⟩
  let P:=AuxiliaryTaggedPoints.points q p y M V Q t.1 t.2
  let key:=FifthOwnThinGrid.label j M V p Q t.1
  have mp := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have cover (v) (hv : v∈P) : key v∈RootGridPairs.grid j := by
    have bv:=box pp hQ hr (AuxiliaryClosePairs.subset (p:=p) (y:=y) t.2 hv)
    have loc:=ActualThinPairs.position jp (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp) bv.1
    change FifthOwnThinGrid.label j M V p Q t.1 v∈RootGridPairs.grid j
    rw [←@labelExact j M V p Q t.1 v bv.2]
    exact loc.1
  have total:=GridPointCounts.byCell P (RootGridPairs.grid j) key cover (fun _=>(1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  rw [RootGridPairs.grid,Finset.sum_product,Finset.sum_comm] at total
  have each:=sum_le_sum (s:=range j) (fun i hi=>sum_le_sum (s:=range j) (fun u hu=>
    (AuxiliaryClosePairs.exactCell (q:=q) (p:=p) (y:=y) (j:=j) (M:=M) (V:=V) (Q:=Q)
      (i:=i) (k:=u) t.2).le.trans (cap i hi u hu)))
  change (P.card:ℝ)≤1048578*m
  refine total.le.trans (each.trans_eq ?_)
  simp only [sum_const,card_range,nsmul_eq_mul]
  have jr : (j:ℝ)≠0:=Nat.cast_ne_zero.mpr jp.ne'
  field_simp [jr] <;> ring

theorem indicator {q : ℕ} (p y j M V Q : ℕ) (t : ℕ×ZMod q) :
    (if good p y j M V Q t then (0:ℝ) else 1)≤
      AuxiliaryActualRationalLaw.failures q p y M V Q t+AuxiliaryRationalGridException.bad p y j M V Q t := by
  unfold good AuxiliaryActualRationalLaw.failures AuxiliaryRationalGridException.bad
  split_ifs <;> norm_num at *
  linarith

end AuxiliaryRationalAddress
set_option linter.hashCommand false in
#print axioms AuxiliaryRationalAddress.supplies
