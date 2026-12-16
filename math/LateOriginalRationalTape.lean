module

public import PhysicalRationalEpochTape
public import LateAuxiliaryTupleLaw
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-! Astra 6.2. The bounded rational packets on the two actual limiting
heights push forward to the original supported typed field draws.
Their exact survival probabilities multiply the joint payoff mean. -/
noncomputable section
namespace LateOriginalRationalTape
open Finset FifthIncoming FifthIncomingNormalization
open OriginalAuxiliaryPool (FieldDraw)
open LateOpenedFamilyBudget (AuxDraw)
open LateUniformOpenedProbes (trip auxiliaryDraws)
open LateAuxiliarySchedule (fieldHeight)
open NativeLateMainRootTape (originalSampler originalSamplerTape sigmaPos)
open NativeLateMainSchedule (sigma)
open NativeLateMainJointLaw (Tape law)
open FiniteExpectation OriginalFieldLaw
open OriginalFiniteCoefficientLaw (vectors)
open scoped Classical BigOperators

set_option maxRecDepth 25000
set_option maxHeartbeats 10500000
set_option synthInstance.maxSize 5900

abbrev mainLaw (k N n : ℕ) (large : 64≤N.size) (env : 0<envSize (M N)) :=
  law k N (M N) (n+2) large env

abbrev auxLaw (k N m : ℕ) (jp : 0<N.size) (auxEnv : 0<envSize (fieldHeight k N)) :=
  LateAuxiliaryTupleLaw.actual (j:=k) (N:=N) (m:=m) jp auxEnv N.size

def packets (k N n m : ℕ) (large : 64≤N.size) (test : ℕ→Bool)
    (F : FieldDraw→List FieldDraw→ℝ) : ℝ :=
  PhysicalRationalEpochTape.one test (originalSampler k N large) (M N) (n+2) N.size
    (fun a=>PhysicalRationalEpochTape.pool test (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N)
      (m+2) N.size N.size (F a))

def totalLive (k N : ℕ) : ℝ :=
  PhysicalRationalEpochTape.live (M N) N.size *
    (PhysicalRationalEpochTape.live (fieldHeight k N) N.size)^N.size

theorem trip_injective : Function.Injective trip := by
  rintro ⟨⟨q,r⟩,xs⟩ ⟨⟨q',r'⟩,ys⟩ h
  change ((q,r,xs):FieldDraw)=(q',r',ys) at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  rfl

theorem aux_injective {k N m s : ℕ} {jp : 0<N.size}
    {auxEnv : 0<envSize (fieldHeight k N)} :
    Function.Injective (auxiliaryDraws (m:=m) (s:=s) (jp:=jp) (pool:=auxEnv)) := by
  intro a b h
  have e : (fun i=>trip (a i).val)=(fun i=>trip (b i).val) := List.ofFn_injective h
  funext i
  exact Subtype.ext (trip_injective (congrFun e i))

theorem main_eq {k N n : ℕ} (large : 64≤N.size) (env : 0<envSize (M N)) (F : FieldDraw→ℝ) :
    (mainLaw k N n large env).mean (fun z=>F (trip z)) =
      OriginalAuxiliaryPool.one (originalSampler k N large) (M N) (n+2) F := by
  let P:=vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) (n+2)
  have h := PhysicalUnmarkedLaw.integrate P (M N) env (fun Q r xs=>F (Q,r,xs))
  have vec (Q r : ℕ) : P.mean (fun xs=>F (Q,r,xs))=
      SamplerTransfer.vector (originalSampler k N large).mean (n+2) (fun xs=>F (Q,r,xs)) := by
    rw [originalSamplerTape]
    exact OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  simp_rw [vec] at h
  exact h

section Typed
variable {k N n m : ℕ} (large : 64≤N.size) (jp : 0<N.size)
  (env : 0<envSize (M N)) (auxEnv : 0<envSize (fieldHeight k N))

abbrev Main := ↥(mainLaw k N n large env).support
abbrev Aux := Fin N.size→AuxDraw k N m jp auxEnv

def encode : Main (k:=k) (n:=n) large env × Aux (m:=m) jp auxEnv → FieldDraw×List FieldDraw :=
  fun p=>(trip p.1.val,auxiliaryDraws p.2)

theorem encode_injective : Function.Injective (encode (k:=k) (n:=n) (m:=m) large jp env auxEnv) := by
  intro a b same
  exact Prod.ext (Subtype.ext (trip_injective (congrArg Prod.fst same))) (aux_injective (congrArg Prod.snd same))

def extend (pay : Main (k:=k) (n:=n) large env → Aux (m:=m) jp auxEnv → ℝ)
    (a : FieldDraw) (xs : List FieldDraw) : ℝ :=
  Function.extend (encode large jp env auxEnv) (fun p=>pay p.1 p.2) (fun _=>0) (a,xs)

theorem extend_at (pay : Main (k:=k) (n:=n) large env → Aux (m:=m) jp auxEnv → ℝ)
    (a : Main (k:=k) (n:=n) large env) (v : Aux (m:=m) jp auxEnv) :
    extend large jp env auxEnv pay (trip a.val) (auxiliaryDraws v)=pay a v :=
  (encode_injective large jp env auxEnv).extend_apply (fun p=>pay p.1 p.2) (fun _=>0) (a,v)

theorem extend_outside (pay : Main (k:=k) (n:=n) large env → Aux (m:=m) jp auxEnv → ℝ)
    (a : FieldDraw) (xs : List FieldDraw)
    (missing : ¬∃p,encode (k:=k) (n:=n) (m:=m) large jp env auxEnv p=(a,xs)) :
    extend large jp env auxEnv pay a xs=0 :=
  Function.extend_apply' (f:=encode (k:=k) (n:=n) (m:=m) large jp env auxEnv)
    (fun p=>pay p.1 p.2) (fun _=>0) (a,xs) missing

def typedMean (pay : Main (k:=k) (n:=n) large env → Aux (m:=m) jp auxEnv → ℝ) : ℝ :=
  (LateAuxiliaryTupleLaw.supported (mainLaw k N n large env)).mean
    (fun z=>(auxLaw k N m jp auxEnv).mean (pay z))

private theorem raw_eq (F : FieldDraw→List FieldDraw→ℝ) :
    OriginalAuxiliaryPool.one (originalSampler k N large) (M N) (n+2)
      (fun a=>OriginalAuxiliaryPool.pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N)
        (m+2) N.size (F a)) =
      typedMean (n:=n) (m:=m) large jp env auxEnv (fun a v=>F (trip a.val) (auxiliaryDraws v)) := by
  let g:=fun a=>OriginalAuxiliaryPool.pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N)
        (m+2) N.size (F a)
  change OriginalAuxiliaryPool.one (originalSampler k N large) (M N) (n+2) g=_
  rw [←main_eq (k:=k) large env g,
    ←LateAuxiliaryTupleLaw.supportedMean (mainLaw k N n large env) (fun a=>g (trip a)),typedMean]
  apply Law.congr
  intro a _
  exact (LateAuxiliaryTupleLaw.mean_eq_pool jp auxEnv large N.size (F (trip a.val))).symm

theorem packet_eq (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (F : FieldDraw→List FieldDraw→ℝ) :
    packets k N n m large test F=
      totalLive k N*typedMean (n:=n) (m:=m) large jp env auxEnv (fun a v=>F (trip a.val) (auxiliaryDraws v)) := by
  let u:=originalSampler k N large
  let v:=AuxiliaryActualRootLaw.sampler N large
  let h:=PhysicalRationalEpochTape.live (fieldHeight k N) N.size^N.size
  let g:=fun a=>OriginalAuxiliaryPool.pool v (fieldHeight k N) (m+2) N.size (F a)
  have pull : OriginalAuxiliaryPool.one u (M N) (n+2) (fun a=>h*g a) =
      h*OriginalAuxiliaryPool.one u (M N) (n+2) g :=
    AuxiliaryCleanTape.scale u (M N) (n+2) h (fun Q r xs=>g (Q,r,xs))
  calc
    _=PhysicalRationalEpochTape.live (M N) N.size*
        OriginalAuxiliaryPool.one u (M N) (n+2) (fun a=>h*g a) := by
      unfold packets
      rw [PhysicalRationalEpochTape.one_eq test correct _ env]
      simp_rw [PhysicalRationalEpochTape.pool_eq test correct _ auxEnv]
      rfl
    _=totalLive k N * OriginalAuxiliaryPool.one u (M N) (n+2) g := by
      rw [pull,←mul_assoc]
      rfl
    _=_ := congrArg (totalLive k N * ·) (raw_eq large jp env auxEnv F)

theorem original (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (pay : Main (k:=k) (n:=n) large env → Aux (m:=m) jp auxEnv → ℝ) :
    packets k N n m large test (extend large jp env auxEnv pay)=
      totalLive k N*typedMean large jp env auxEnv pay := by
  rw [packet_eq large jp env auxEnv test correct]
  congr 1
  unfold typedMean
  apply Law.congr
  intro a _
  apply Law.congr
  intro v _
  exact extend_at large jp env auxEnv pay a v

end Typed
end LateOriginalRationalTape
set_option linter.hashCommand false in
#print axioms LateOriginalRationalTape.extend_at
set_option linter.hashCommand false in
#print axioms LateOriginalRationalTape.original
