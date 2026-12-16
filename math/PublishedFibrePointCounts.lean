module

public import CantorPointCountFibres
public import Batteries.Tactic.OpenPrivate
public import LPPFinalNativeFibres
import all CantorPointCountFibres

@[expose] public section

/-! Astra 6.2. The raw quintic fibres used by the source audit imply
the exact two-projective-count fibres required by the stopped algorithm. -/
namespace PublishedFibrePointCounts
open CantorPointCountFibres GuardedCantorRecognition
open private odd_prime_large from CantorPointCountFibres

theorem convert (h : PublishedFibres) : LPPPointCountFibres := by
  intro p _ _ _ hp
  obtain ⟨curves,bad,num,models,odds⟩:=h p hp
  refine ⟨curves,bad,num,models,?_⟩
  intro n le hi outside
  apply (odds n le hi outside).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro f hf
  obtain ⟨mem,order⟩:=Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨mem,order ▸ reduced_point_count_twice f (odd_prime_large hp) (models f mem).2⟩

theorem sources (stark : LPPStarkGeometry.Proposition42)
    (polynomial : LPPConductorLocalDegree.PolynomialInput)
    (rosser : LPPPrimeProduct59.RosserSchoenfeld)
    (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) : LPPPointCountFibres :=
  convert (LPPFinalNativeFibres.published_by_sources stark polynomial rosser picard geometry)
end PublishedFibrePointCounts
set_option linter.hashCommand false in
#print axioms PublishedFibrePointCounts.sources
