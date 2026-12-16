module

public import LateAuxiliaryPhysicalFibre

@[expose] public section

/-! Astra 6.2. Sum conditional-fibre inequalities over the exact
normalized late auxiliary root draw and its actual setup restriction. -/
noncomputable section
namespace LateAuxiliaryRealizedMix
open Real Finset FifthIncoming FiniteExpectation OriginalFieldLaw
open LateAuxiliaryPhysicalLaw
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open AuxiliaryPrintedNativeMoments (weight)
open PhysicalAuxiliaryCountLaw (tape)
open PhysicalAcceptedMoments (accept)
open NativeAuxiliarySamplerLaw (coeff probRoot)
open scoped Classical BigOperators
set_option maxHeartbeats 7600000
set_option maxRecDepth 23000

variable {N : ℕ} (T : LateAuxiliaryRationalTape.Setup N)

def label (F : ℕ→(ℕ×ZMod T.q)→ℝ) (z : PhysicalRootedLaw.Tape×ZMod T.q) := F z.1.1.1 (z.1.1.2,z.2)

def word (F : ℕ→(ℕ×ZMod T.q)→List (Option ℤ)→ℝ) (z : PhysicalRootedLaw.Tape×ZMod T.q) :=
  F z.1.1.1 (z.1.1.2,z.2) z.1.2

def fibre (Q : ℕ) (t : ℕ×ZMod T.q) : Law (List (Option ℤ)) :=
  tape (Q:=Q) (r:=t.1) N T.jp (T.f Q t.1) t.2

def guard (Q : ℕ) (t : ℕ×ZMod T.q) : List (Option ℤ)→Prop :=
  letI : NeZero N := ⟨T.pos.ne'⟩
  accept (N:=N) Q t.1 (T.f Q t.1)

theorem weightNonneg (Q : ℕ) (t : ℕ×ZMod T.q) : 0≤weight N T.f Q t := by
  rw [←probRoot T.jp T.f ⟨Q,t⟩]
  exact mul_nonneg (Nat.cast_nonneg _) ((coeff T.n N T.jp).mean_nonneg (fun xs _=>by split <;> norm_num))

theorem meanWord (mp : 0<PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1))
    (F : ℕ→(ℕ×ZMod T.q)→List (Option ℤ)→ℝ) :
    (PhysicalRootedLaw.rooted (raw T) (mark T) mp).mean (word T F)=
      avg T.q T.height (fun Q t=>weight N T.f Q t*(fibre T Q t).mean (F Q t))/
        PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1) := by
  rw [PhysicalRootedLaw.mean]
  unfold word
  rw [LateAuxiliaryPhysicalFibre.labels T (fun Q a s xs=>F Q (a,s) xs)]
  rfl

theorem meanLabel (mp : 0<PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1))
    (F : ℕ→(ℕ×ZMod T.q)→ℝ) :
    (PhysicalRootedLaw.rooted (raw T) (mark T) mp).mean (label T F)=
      avg T.q T.height (fun Q t=>weight N T.f Q t*F Q t)/PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1) := by
  change _=(avg T.q T.height (fun Q t=>weight N T.f Q t*F Q t))/_
  have e := meanWord T mp (fun Q t _=>F Q t)
  simpa only [Law.mean_const] using! e

theorem meanAccepted (mp : 0<PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1))
    (ap : 0<(PhysicalRootedLaw.rooted (raw T) (mark T) mp).prob (fun z=>setup T z.1))
    (F : ℕ→(ℕ×ZMod T.q)→ℝ) :
    let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
    let A := fun z : PhysicalRootedLaw.Tape×ZMod T.q=>setup T z.1
    (conditioned J A).mean (label T F)=
      avg T.q T.height (fun Q t=>weight N T.f Q t*((fibre T Q t).prob (guard T Q t)*F Q t))/
        (PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if A z then 1 else 0)) := by
  intro J A
  let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
  let a := PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if A z then 1 else 0)
  have id : J.prob A=a/m := PhysicalRootedLaw.mean _ _ mp _
  have ap' : 0<a := (div_pos_iff_of_pos_right mp).mp (id ▸ ap)
  rw [PhysicalRootedLaw.accepted _ _ mp (setup T) ap']
  have e := LateAuxiliaryPhysicalFibre.labels T (fun Q a s xs=>if guard T Q (a,s) xs then F Q (a,s) else 0)
  rw [show (fun z : PhysicalRootedLaw.Tape×ZMod T.q=>if setup T z.1 then label T F z else 0)=
    (fun z=>if guard T z.1.1.1 (z.1.1.2,z.2) z.1.2 then F z.1.1.1 (z.1.1.2,z.2) else 0) from rfl,e]
  congr 1
  apply congrArg (avg T.q T.height)
  funext Q t
  congr 1
  let P := fibre T Q t
  let B := guard T Q t
  have e : (fun xs=>if B xs then F Q t else 0)=fun xs=>F Q t*(if B xs then 1 else 0) := by
    funext xs
    split <;> simp
  change P.mean (fun xs=>if B xs then F Q t else 0)=P.prob B*F Q t
  rw [e,P.mean_scale]
  exact mul_comm _ _

theorem originalBound (mp : 0<PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1))
    (F G : ℕ→(ℕ×ZMod T.q)→ℝ) (E : ℕ→(ℕ×ZMod T.q)→List (Option ℤ)→ℝ) (c : ℝ)
    (bound : ∀Q∈fieldPrimes T.height,∀t∈labels T.q T.height Q,
      F Q t≤G Q t+c*(fibre T Q t).mean (E Q t)) :
    let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
    J.mean (label T F)≤J.mean (label T G)+c*J.mean (word T E) := by
  intro J
  rw [meanLabel T mp F,meanLabel T mp G,meanWord T mp E]
  let M := T.height
  let H := fun Q t=>weight N T.f Q t*G Q t
  let I := fun Q t=>weight N T.f Q t*(fibre T Q t).mean (E Q t)
  have h := avgMono (q:=T.q) (M:=M) (f:=fun Q t=>weight N T.f Q t*F Q t) (g:=fun Q t=>H Q t+c*I Q t)
    (fun Q hQ t ht=>(mul_le_mul_of_nonneg_left (bound Q hQ t ht) (weightNonneg T Q t)).trans_eq (by
      dsimp only [H,I];ring))
  rw [avgAdd,avgScale] at h
  exact (div_le_div_of_nonneg_right h mp.le).trans_eq (by ring)

theorem acceptedBound (mp : 0<PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1))
    (ap : 0<(PhysicalRootedLaw.rooted (raw T) (mark T) mp).prob (fun z=>setup T z.1))
    (F G : ℕ→(ℕ×ZMod T.q)→ℝ) (E : ℕ→(ℕ×ZMod T.q)→List (Option ℤ)→ℝ) (c : ℝ)
    (bound : ∀Q∈fieldPrimes T.height,∀t∈labels T.q T.height Q,
      (fibre T Q t).prob (guard T Q t)*F Q t≤
        (fibre T Q t).prob (guard T Q t)*G Q t+c*(fibre T Q t).mean (E Q t)) :
    let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
    let A := fun z : PhysicalRootedLaw.Tape×ZMod T.q=>setup T z.1
    let K := conditioned J A
    K.mean (label T F)≤K.mean (label T G)+c*(J.mean (word T E)/J.prob A) := by
  intro J A K
  rw [meanAccepted T mp ap F,meanAccepted T mp ap G,meanWord T mp E]
  let M := T.height
  let H := fun Q t=>weight N T.f Q t*((fibre T Q t).prob (guard T Q t)*G Q t)
  let I := fun Q t=>weight N T.f Q t*(fibre T Q t).mean (E Q t)
  let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
  let a := PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if A z then 1 else 0)
  have id : J.prob A=a/m := PhysicalRootedLaw.mean _ _ mp _
  rw [id,div_div_div_cancel_right₀ mp.ne']
  have ap' : 0<a := (div_pos_iff_of_pos_right mp).mp (id ▸ ap)
  have h := avgMono (q:=T.q) (M:=M)
    (f:=fun Q t=>weight N T.f Q t*((fibre T Q t).prob (guard T Q t)*F Q t))
    (g:=fun Q t=>H Q t+c*I Q t)
    (fun Q hQ t ht=>(mul_le_mul_of_nonneg_left (bound Q hQ t ht) (weightNonneg T Q t)).trans_eq (by
      dsimp only [H,I];ring))
  rw [avgAdd,avgScale] at h
  exact (div_le_div_of_nonneg_right h ap'.le).trans_eq (by ring)

end LateAuxiliaryRealizedMix
#print axioms LateAuxiliaryRealizedMix.originalBound
#print axioms LateAuxiliaryRealizedMix.acceptedBound
