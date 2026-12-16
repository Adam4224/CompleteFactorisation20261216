module

public import PhysicalRationalBits
public import PhysicalOriginalEpochLaw

@[expose] public section

/-! Astra 6.2. Apply the accepted rational draw law to the actual main
coefficient law and the actual auxiliary coefficient law on every
opened slot. Early exits can only improve the all-rational-slots
completed comparison. -/
noncomputable section
namespace PhysicalRationalEpochTape

open Filter Real FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthIncomingNormalization (M)
open AuxiliaryPrintedProfile AuxiliaryPrintedScales OriginalAuxiliaryPool
open OriginalRationalFieldDraw OriginalRationalFieldExecution PhysicalRationalBits
open PrivateVirtualUniform (indicator)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def live (M b : ℕ) : ℝ :=
  (1-(1-primeRate M)^b^3)*(1-(1-offsetRate M)^b^2)

def continuation (s : Sampler) (n : ℕ) (f : FieldDraw→ℝ) :
    Option (ℕ×ℕ)→ℝ
  | none => 0
  | some (Q,r) => SamplerTransfer.vector s.mean n (fun xs=>f (Q,r,xs))

def one (test : ℕ→Bool) (s : Sampler) (M n b : ℕ) (f : FieldDraw→ℝ) : ℝ :=
  uniform (fun t : DrawBits M (b^3) (b^2)=>continuation s n f (drawBits test M (b^3) (b^2) t))

theorem one_eq (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (s : Sampler)
    {M n b : ℕ} (room : 0<envSize M) (f : FieldDraw→ℝ) :
    one test s M n b f=live M b*OriginalAuxiliaryPool.one s M n f := by
  unfold one
  rw [draw_law test correct M (b^3) (b^2),finiteLaw room]
  simp only [continuation,mul_zero,add_zero]
  rfl

def pool (test : ℕ→Bool) (s : Sampler) (M n b : ℕ) :
    ℕ→(List FieldDraw→ℝ)→ℝ
  | 0,f => f []
  | k+1,f => one test s M n b (fun z=>pool test s M n b k (fun tail=>f (z::tail)))

theorem pool_eq (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (s : Sampler)
    {M n b : ℕ} (room : 0<envSize M) (k : ℕ) (f : List FieldDraw→ℝ) :
    pool test s M n b k f=(live M b)^k*OriginalAuxiliaryPool.pool s M n k f := by
  induction k generalizing f with
  | zero => simp [pool,OriginalAuxiliaryPool.pool]
  | succ k ih =>
    rw [pool,OriginalAuxiliaryPool.pool,one_eq test correct s room]
    simp_rw [ih]
    have c := AuxiliaryCleanTape.scale s M n ((live M b)^k)
      (fun Q r xs=>OriginalAuxiliaryPool.pool s M n k (fun tail=>f ((Q,r,xs)::tail)))
    change OriginalAuxiliaryPool.one s M n
      (fun z=>live M b^k * OriginalAuxiliaryPool.pool s M n k (fun tail=>f (z::tail))) =
      live M b^k * OriginalAuxiliaryPool.one s M n
        (fun z=>OriginalAuxiliaryPool.pool s M n k (fun tail=>f (z::tail))) at c
    rw [c,pow_succ]
    ring

variable {N n m : ℕ} (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)

def J (test : ℕ→Bool) (f : FieldDraw→List FieldDraw→ℝ) : ℝ :=
  one test (originalSampler N large sp) (M N) (n+2) N.size
    (fun a=>pool test (AuxiliaryActualRootLaw.sampler N large) (height d N) (m+2) N.size N.size (f a))

def totalLive (N : ℕ) : ℝ :=
  live (M N) N.size*(live (height d N) N.size)^N.size

theorem original (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (main : 0<envSize (M N)) (aux : 0<envSize (height d N)) (f : FieldDraw→List FieldDraw→ℝ) :
    J (n:=n) (m:=m) large sp test f=
      totalLive N*PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp f := by
  unfold J totalLive
  rw [one_eq test correct _ main]
  simp_rw [pool_eq test correct _ aux]
  have c := AuxiliaryCleanTape.scale (originalSampler N large sp) (M N) (n+2)
    ((live (height d N) N.size)^N.size)
      (fun Q r xs=>OriginalAuxiliaryPool.pool (AuxiliaryActualRootLaw.sampler N large)
        (height d N) (m+2) N.size (f (Q,r,xs)))
  change OriginalAuxiliaryPool.one (originalSampler N large sp) (M N) (n+2)
    (fun a=>(live (height d N) N.size)^N.size *
      OriginalAuxiliaryPool.pool (AuxiliaryActualRootLaw.sampler N large) (height d N) (m+2) N.size (f a)) =
      (live (height d N) N.size)^N.size *
        PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp f at c
  rw [c,mul_assoc]

end PhysicalRationalEpochTape
