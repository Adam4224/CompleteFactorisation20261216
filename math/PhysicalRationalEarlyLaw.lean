module

public import PhysicalRationalGcd

@[expose] public section

/-! Astra 6.2. Integrate the early denominator-factor scanner over the
original independent rational tapes and Gaussian coordinate laws. -/
noncomputable section
namespace PhysicalRationalEarlyLaw

open Finset FifthWindowCase FifthIncoming FifthIncomingPublic OriginalAuxiliaryPool
open AuxiliaryPrintedProfile AuxiliaryPrintedScales
open FifthIncomingNormalization (M)
open PhysicalRationalGcd PhysicalRationalBits OriginalRationalFieldExecution OriginalPhysicalSetupPool
open FieldIncidences (Form)
open MainInternalChildLoop (Outcome)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def one (s : Sampler) (M n b : ℕ) (f : Packet M b→ℝ) : ℝ :=
  uniform (fun t : DrawBits M (b^3) (b^2) =>
    SamplerTransfer.vector s.mean n (fun xs => f ⟨t,xs⟩))

theorem one_mono (s : Sampler) (M n b : ℕ) (f g : Packet M b→ℝ)
    (h : ∀ t,f t≤g t) : one s M n b f≤one s M n b g := by
  unfold one uniform
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro t _
  exact FiniteGaussianRoot.listOrdered s.mean s.mono n _ _ (fun xs=>h ⟨t,xs⟩)

theorem one_zero (s : Sampler) (M n b : ℕ) : one s M n b (fun _=>0)=0 := by
  simp [one,uniform,vectorConst]

theorem one_gate (test : ℕ→Bool) (s : Sampler) (M n b : ℕ) (f : FieldDraw→ℝ) :
    one s M n b (fun t=> (received test t).elim 0 f)=
      PhysicalRationalEpochTape.one test s M n b f := by
  unfold one PhysicalRationalEpochTape.one
  apply congrArg uniform
  funext t
  cases o : drawBits test M (b^3) (b^2) t with
  | none =>
    simp only [received,o,PhysicalRationalEpochTape.continuation]
    exact vectorConst s 0 n
  | some q =>
    obtain ⟨q,r⟩ := q
    simp only [received,o,PhysicalRationalEpochTape.continuation]
    rfl

def pool (s : Sampler) (M n b : ℕ) : ℕ→(List (Packet M b)→ℝ)→ℝ
  | 0,f => f []
  | k+1,f => one s M n b (fun t=>pool s M n b k (fun tail=>f (t::tail)))

theorem pool_mono (s : Sampler) (M n b k : ℕ) (f g : List (Packet M b)→ℝ)
    (h : ∀ ts,f ts≤g ts) : pool s M n b k f≤pool s M n b k g := by
  induction k generalizing f g with
  | zero => exact h []
  | succ k ih =>
    unfold pool
    apply one_mono
    intro t
    exact ih _ _ (fun ts=>h (t::ts))

theorem pool_zero (s : Sampler) (M n b k : ℕ) : pool s M n b k (fun _=>0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pool,ih,one_zero]

theorem pool_gate (test : ℕ→Bool) (s : Sampler) (M n b k : ℕ) (f : List FieldDraw→ℝ) :
    pool s M n b k (fun ts=>(supportedAux test ts).elim 0 f)=
      PhysicalRationalEpochTape.pool test s M n b k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    unfold pool PhysicalRationalEpochTape.pool
    rw [←one_gate]
    apply congrArg (one s M n b)
    funext t
    cases h : received test t with
    | none =>
      simp only [supportedAux,h,Option.elim_none]
      exact pool_zero s M n b k
    | some a =>
      simp only [h,Option.elim_some,supportedAux,Option.bind_some]
      rw [←ih (fun tail=>f (a::tail))]
      apply congrArg (pool s M n b k)
      funext ts
      cases supportedAux test ts <;> rfl

def gate (test : ℕ→Bool) {M A b : ℕ} (f : FieldDraw→List FieldDraw→ℝ)
    (t : Packet M b) (ts : List (Packet A b)) : ℝ :=
  (received test t).elim 0 (fun a=>(supportedAux test ts).elim 0 (f a))

def J {N n m : ℕ} (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : Packet (M N) N.size→List (Packet (height d N) N.size)→ℝ) : ℝ :=
  one (originalSampler N large sp) (M N) (n+2) N.size
    (fun t=>pool (AuxiliaryActualRootLaw.sampler N large) (height d N) (m+2) N.size N.size (f t))

theorem original_gate {N n m : ℕ} (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (test : ℕ→Bool) (f : FieldDraw→List FieldDraw→ℝ) :
    J (n:=n) (m:=m) large sp (gate test f)=PhysicalRationalEpochTape.J (n:=n) (m:=m) large sp test f := by
  unfold J PhysicalRationalEpochTape.J
  rw [←one_gate]
  apply congrArg (one _ _ _ _)
  funext t
  cases h : received test t with
  | none =>
    have e : gate test (A:=height d N) f t=(fun _=>0) := funext (fun _=>by simp [gate,h])
    rw [e,pool_zero]
    rfl
  | some a =>
    have e : gate test (A:=height d N) f t=(fun ts=>(supportedAux test ts).elim 0 (f a)) :=
      funext (fun _=>by simp [gate,h])
    rw [e,pool_gate]
    rfl

theorem J_mono {N n m : ℕ} (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f g : Packet (M N) N.size→List (Packet (height d N) N.size)→ℝ) (h : ∀ t ts,f t ts≤g t ts) :
    J (n:=n) (m:=m) large sp f≤J (n:=n) (m:=m) large sp g := by
  apply one_mono
  intro t
  exact pool_mono _ _ _ _ _ _ _ (h t)

def stoppedPay (test : ℕ→Bool) {N n m A B b : ℕ} [NeZero N]
    (main : ℕ→ℕ→Form (n+2)) (aux : ℕ→ℕ→Form (m+2))
    (factorScore : ℕ→ℝ) (f : FieldDraw→List FieldDraw→ℝ) (t : Packet A b) (ts : List (Packet B b)) : ℝ :=
  match run (N:=N) test main aux t ts with
  | .factor j _ => factorScore j
  | .failed => 0
  | .row _ => gate test f t ts

theorem gate_le_stoppedPay (test : ℕ→Bool) {N n m A B b : ℕ} [NeZero N]
    (main : ℕ→ℕ→Form (n+2)) (aux : ℕ→ℕ→Form (m+2))
    (score : ℕ→ℝ) (scorepos : ∀ j,0≤score j)
    (f : FieldDraw→List FieldDraw→ℝ)
    (fail : ∀ a as,execute (physical (N:=N) main) (physical (N:=N) aux) a as=.failed → f a as=0)
    (factor : ∀ a as j proof,execute (physical (N:=N) main) (physical (N:=N) aux) a as=.factor j proof →
      f a as=score j)
    (t : Packet A b) (ts : List (Packet B b)) :
    gate test f t ts≤stoppedPay (N:=N) test main aux score f t ts := by
  cases h : received test t with
  | none =>
    simp only [stoppedPay,gate,h,Option.elim_none]
    cases run (N:=N) test main aux t ts with
    | failed => exact le_rfl
    | factor j p => exact scorepos _
    | row _ => exact le_rfl
  | some a =>
    cases hs : supportedAux test ts with
    | none =>
      simp only [stoppedPay,gate,h,hs,Option.elim_some,Option.elim_none]
      cases run (N:=N) test main aux t ts with
      | failed => exact le_rfl
      | factor j p => exact scorepos _
      | row _ => exact le_rfl
    | some as =>
      unfold stoppedPay
      rw [completed test main aux t ts a as h hs]
      simp only [gate,h,hs,Option.elim_some]
      cases e : execute (physical (N:=N) main) (physical (N:=N) aux) a as with
      | failed => exact (fail a as e).le
      | factor j p => exact (factor a as j p e).le
      | row fs => simp only [gate,h,hs,Option.elim_some,le_refl]

theorem from_original {N n m : ℕ} [NeZero N]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (test : ℕ→Bool)
    (main : ℕ→ℕ→Form (n+2)) (aux : ℕ→ℕ→Form (m+2))
    (score : ℕ→ℝ) (scorepos : ∀ j,0≤score j)
    (f : FieldDraw→List FieldDraw→ℝ)
    (fail : ∀ a as,execute (physical (N:=N) main) (physical (N:=N) aux) a as=.failed → f a as=0)
    (factor : ∀ a as j proof,execute (physical (N:=N) main) (physical (N:=N) aux) a as=.factor j proof →
      f a as=score j) :
    PhysicalRationalEpochTape.J (n:=n) (m:=m) large sp test f≤
      J (n:=n) (m:=m) large sp (stoppedPay (N:=N) test main aux score f) := by
  rw [←original_gate]
  exact J_mono large sp _ _ (gate_le_stoppedPay test main aux score scorepos f fail factor)

end PhysicalRationalEarlyLaw
