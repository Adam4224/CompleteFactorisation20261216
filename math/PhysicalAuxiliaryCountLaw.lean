module

public import PhysicalMarkedGuardMeasure
public import AuxiliaryPrintedNativeMoments
public import AuxiliaryCompletedLaw

@[expose] public section

/-! Astra 6.2. A single raw list law for both the unmarked and the
root-marked requests in the twenty-row auxiliary schedule. -/
noncomputable section
namespace PhysicalAuxiliaryCountLaw
open Finset Real OriginalFieldLaw PhysicalFiniteSampler OriginalFiniteCoefficientLaw
open OriginalSignedRootTape PhysicalAcceptedMoments CompatibleFiniteRoots
open AuxiliaryPrintedScales AuxiliarySquareExpansion AuxiliaryFiniteTransfer
open scoped Classical BigOperators
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

def emptySystem (d : ℕ) : System (Fin 0) d where
  p i:=Fin.elim0 i
  r i:=Fin.elim0 i
  prime i:=Fin.elim0 i
  cop:=fun {i}=>Fin.elim0 i
  value i:=Fin.elim0 i
  base i:=Fin.elim0 i
  mult i:=Fin.elim0 i
  distinct i:=Fin.elim0 i
  degree i:=Fin.elim0 i
  invert i:=Fin.elim0 i

theorem emptyEvent (d : ℕ) : (emptySystem d).event=Set.univ := by
  ext x
  simp only [System.event,Set.mem_setOf_eq,Set.mem_univ,iff_true,System.solutions,Finset.mem_filter,Finset.mem_univ,true_and]
  intro i
  exact Fin.elim0 i

def tape {n q Q r : ℕ} (N : ℕ) (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :=
  let C:=vectors (noise N) N.size (Nat.pow_pos (by decide)) jp (n+2)
  if q=1 then C else conditioned C (accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s))

def completed {d : ℕ} (xs : List (Option ℤ)) : Option (Fin d→ℤ) :=
  if xs=VectorCoefficientLaw.listed (decode d xs) then some (decode d xs) else none

theorem read {n q Q r : ℕ} (N : ℕ) (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (F : (Fin (n+2)→ℤ)→ℝ) :
    (tape (Q:=Q) (r:=r) N jp f s).mean (DyadicSearchLaw.completed F)=finite (Q:=Q) (r:=r) N f s F := by
  by_cases q1 : q=1
  · simp only [tape,finite,if_pos q1]
    exact OriginalFiniteCoefficientLaw.original (noise N) N.size (Nat.pow_pos (by decide)) jp (n+2) _
  let E:=FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let σ:=noise N
  let C:=vectors σ N.size (Nat.pow_pos (by decide)) jp (n+2)
  let S:=accepts id E
  have pos : 0<finiteMass N.size σ E:=by simpa only [AuxiliarySquareExpansion.mass,if_neg q1] using mp
  have eq:=OriginalFieldLaw.conditionalIntegral C S (DyadicSearchLaw.completed F)
  have joint : C.mean (keep S (DyadicSearchLaw.completed F))=
      DyadicCoefficientDraw.tape σ N.size (n+2) (DyadicSearchLaw.completed (E.indicator F)) := by
    refine (OriginalFiniteCoefficientLaw.original σ N.size (Nat.pow_pos (by decide)) jp (n+2)
      (keep S (DyadicSearchLaw.completed F))).trans ?_
    apply congrArg (DyadicCoefficientDraw.tape σ N.size (n+2))
    funext xs
    simp only [keep,S,accepts,id_eq,DyadicSearchLaw.completed]
    by_cases h : xs=VectorCoefficientLaw.listed (decode (n+2) xs)
    · rw [if_pos h,if_pos h]
      by_cases he : decode (n+2) xs∈E
      · rw [if_pos ⟨h,he⟩,Set.indicator_of_mem he]
      · rw [if_neg (fun z=>he z.2),Set.indicator_of_notMem he]
    · rw [if_neg h,if_neg h,if_neg (fun z=>h z.1)]
  have sm : C.prob S=finiteMass N.size σ E:=PhysicalMarkedGuardMeasure.mass _ _ _ _ _
  rw [sm,joint] at eq
  change (if q=1 then C else conditioned C S).mean _=_
  rw [if_neg q1,finite,if_neg q1]
  exact (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans eq)

theorem integrate {n q Q r : ℕ} (N : ℕ) (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (F : Option (Fin (n+2)→ℤ)→ℝ) :
    (tape (Q:=Q) (r:=r) N jp f s).mean (fun xs=>F (completed xs))=
      AuxiliaryCompletedLaw.expectation (Q:=Q) (r:=r) N f s F := by
  let P:=tape (Q:=Q) (r:=r) N jp f s
  let val:=DyadicSearchLaw.completed (fun a=>F (some a))
  let full:=DyadicSearchLaw.completed (fun (_ : Fin (n+2)→ℤ)=>1)
  have onTape (xs) : F (completed xs)=val xs+(F none)*(1-full xs):=by
    simp only [completed,val,full,DyadicSearchLaw.completed]
    split_ifs <;> ring
  have h : P.mean (fun xs=>F (completed xs))=P.mean val+F none*(1-P.mean full):=by
    simp_rw [onTape]
    rw [P.mean_add,P.mean_scale,P.mean_sub,P.mean_const]
  rw [h]
  dsimp only [P,val,full]
  rw [read N jp f s mp,read N jp f s mp]
  unfold AuxiliaryCompletedLaw.expectation AuxiliaryCompletedLaw.missing
  ring

end PhysicalAuxiliaryCountLaw
#print axioms PhysicalAuxiliaryCountLaw.integrate
