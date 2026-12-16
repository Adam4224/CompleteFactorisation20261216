module

public import AuxiliaryObservedTape
public import LateAuxiliaryRootLaw
public import PhysicalUnmarkedLaw

@[expose] public section

/-! Astra 6.2. Integration of a coefficient-fibre comparison on the literal auxiliary tapes, including the incomplete unmarked word. -/
noncomputable section
namespace PhysicalAuxiliaryObservedMix
open Filter Real Finset FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryFiniteTransfer AuxiliarySquareExpansion
open AuxiliaryPrintedNativeMoments (weight markedTape)
open AuxiliaryCompletedLaw (expectation)
open AuxiliaryOriginalMoment (avg avgMono)
open AuxiliaryTaggedEnergy (labels)
open scoped Classical BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def observation (d : ℕ) (xs : List (Option ℤ)) : Option (Fin d→ℤ) :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs) then some (PhysicalFiniteSampler.decode d xs) else none

theorem unmarked {n Q r N : ℕ} (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod 1)
    (F : Option (Fin (n+2)→ℤ)→ℝ) :
    DyadicCoefficientDraw.tape (noise N) N.size (n+2) (fun xs=>F (observation (n+2) xs))=
      expectation (Q:=Q) (r:=r) N f s F := by
  let σ:=noise N
  let P:=OriginalFiniteCoefficientLaw.vectors σ N.size (Nat.pow_pos (by decide)) jp (n+2)
  let X:=DyadicSearchLaw.completed (fun a : Fin (n+2)→ℤ=>F (some a))
  let T:=DyadicSearchLaw.completed (fun _ : Fin (n+2)→ℤ=>(1:ℝ))
  have eq : (fun xs=>F (observation (n+2) xs))=(fun xs=>X xs+F none*(1-T xs)):=by
    funext xs
    by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) 
    · simp only [observation,DyadicSearchLaw.completed,X,T,if_pos h,sub_self,mul_zero,add_zero]
    · simp only [observation,DyadicSearchLaw.completed,X,T,if_neg h,sub_zero,mul_one,zero_add]
  have tape (g : List (Option ℤ)→ℝ) : P.mean g=DyadicCoefficientDraw.tape σ N.size (n+2) g:=
    OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  rw [eq,←tape,P.mean_add,P.mean_scale,P.mean_sub,P.mean_const,tape,tape]
  unfold expectation AuxiliaryCompletedLaw.missing
  simp only [finite,if_pos rfl]
  change _=DyadicCoefficientDraw.tape σ N.size (n+2) X+
    (1-DyadicCoefficientDraw.tape σ N.size (n+2) T)*F none
  ring

theorem markedAbove {N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→Option (Fin (n+2)→ℤ)→ℝ)
    (G : ℕ→ℕ→ZMod q→ℝ)
    (pos : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,admissible q Q r s →0<mass (Q:=Q) (r:=r) N (f Q r) s)
    (bound : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,admissible q Q r s →
      expectation (Q:=Q) (r:=r) N (f Q r) s (F Q r s)≤G Q r s) :
    let ν:=markedMean (AuxiliaryActualRootLaw.sampler N large) M f (q:=q)
    ν (fun Q r s xs=>F Q r s (some (PhysicalFiniteSampler.decode (n+2) xs)))≤ν (fun Q r s _=>G Q r s):=by
  intro ν
  let F':=fun Q r s (c : Fin (n+2)→ℤ)=>F Q r s (some c)
  let G':=fun Q r s (_c : Fin (n+2)→ℤ)=>G Q r s
  have ef:=markedTape large f F' pos
  have eg:=markedTape large f G' pos
  apply ef.symm.le.trans
  apply le_trans _ eg.le
  apply avgMono
  intro Q hQ t ht
  have hh:=mem_filter.mp ht
  have hr:=(mem_product.mp hh.1).1
  have ad : admissible q Q t.1 t.2:=sub_ne_zero.mp (isUnit_iff_ne_zero.mp hh.2)
  have pp:=pos Q hQ t.1 hr t.2 ad
  have p:=bound Q hQ t.1 hr t.2 ad
  rw [AuxiliaryCompletedLaw.root (f Q t.1) t.2 (Fact.out : q.Prime).ne_one pp] at p
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) pp.le)
  change _≤finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun _=>G Q t.1 t.2)
  have eq:=AuxiliaryCompletedLaw.constant (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (G Q t.1 t.2)
  rw [AuxiliaryCompletedLaw.root (f Q t.1) t.2 (Fact.out : q.Prime).ne_one pp] at eq
  exact p.trans_eq eq.symm
end PhysicalAuxiliaryObservedMix
#print axioms PhysicalAuxiliaryObservedMix.unmarked
#print axioms PhysicalAuxiliaryObservedMix.markedAbove
