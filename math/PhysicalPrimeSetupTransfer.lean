module

public import PhysicalPrimeMomentTransfer
import all AcceptedCountTransfer

@[expose] public section

/-! Astra 6.2. Stability of a bounded reference under actual setup acceptance. -/
noncomputable section
namespace PhysicalPrimeSetupTransfer
open FiniteExpectation OriginalFieldLaw Finset Real
open private split_mean from AcceptedCountTransfer
open scoped Classical

theorem supported {Ω : Type*} (P : Law Ω) (A : Ω→Prop) :
    (conditioned P A).support⊆P.support := by
  unfold conditioned
  split
  · exact filter_subset _ _
  · exact fun _ h=>h

theorem bounded {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (f : Ω→ℝ) (K : ℝ)
    (range : ∀x∈P.support,0≤f x ∧ f x≤K) (half : 1/2≤P.prob A) :
    |(conditioned P A).mean f-P.mean f|≤2*K*(1-P.prob A):=by
  let a:=P.prob A
  let δ:=1-a
  let B:=fun x=>¬A x
  have complement:=AcceptedCountTransfer.complement P A
  have eqB : P.prob B=δ:=by dsimp only [δ,a,B];linarith only [complement]
  have dn : 0≤δ:=eqB ▸ (P.mean_nonneg (fun _ _=>by split <;> norm_num) : 0≤P.prob B)
  have mu : 0≤P.mean f:=P.mean_nonneg fun x hx=>(range x hx).1
  have maxMu : P.mean f≤K:=(P.mono (g:=fun _=>K) fun x hx=>(range x hx).2).trans_eq (P.mean_const K)
  have rem := P.mono (f:=keep B f) (g:=fun x=>K*(if B x then 1 else 0)) (fun x hx=>by
    dsimp only [keep];by_cases h : B x
    · simp only [if_pos h,mul_one];exact (range x hx).2
    · simp only [if_neg h,mul_zero,le_refl])
  rw [P.mean_scale] at rem
  have flag : P.mean (fun x=>if B x then (1:ℝ) else 0)=P.prob B:=by
    apply P.congr;intro x _;split_ifs <;> rfl
  rw [flag,eqB] at rem
  have non : 0≤P.mean (keep B f):=P.mean_nonneg (fun x hx=>by
    dsimp only [keep];split
    · exact (range x hx).1
    · rfl)
  have lhs:=conditionalIntegral P A f
  have full:=split_mean P A f
  change P.mean f=P.mean (keep A f)+P.mean (keep B f) at full
  let T:=(conditioned P A).mean f-P.mean f
  have eq : a*T=δ*P.mean f-P.mean (keep B f):=by
    dsimp only [T,δ,a];nlinarith only [lhs,full]
  have b : |a*T|≤K*δ:=by
    rw [eq,abs_le]
    have l:=mul_nonneg dn mu
    have u:=mul_le_mul_of_nonneg_left maxMu dn
    constructor <;> nlinarith only [non,rem,l,u]
  have ap : 0≤a:= (by norm_num : (0:ℝ)≤1/2).trans half
  rw [abs_mul,abs_of_nonneg ap] at b
  have lower:=mul_le_mul_of_nonneg_right half (abs_nonneg T)
  change |T|≤2*K*δ
  linarith only [lower,b]

theorem square {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (X b : Ω→ℝ) (h : ℝ)
    (half : 1/2≤P.prob A) (err : P.mean (fun x=>(X x-b x)^2)≤h) :
    (conditioned P A).mean (fun x=>(X x-b x)^2)≤2*h:=by
  let R:=fun x=>X x-b x
  let L:=conditioned P A
  let M:=L.mean (fun x=>(R x)^2)
  have pos : 0≤M:=L.mean_nonneg (fun _ _=>sq_nonneg _)
  have z:=(AcceptedCountTransfer.square_restriction P A R).trans err
  have h₁:=mul_le_mul_of_nonneg_right half pos
  change P.prob A*M≤h at z
  change M≤2*h
  linarith only [z,h₁]

end PhysicalPrimeSetupTransfer
#print axioms PhysicalPrimeSetupTransfer.bounded
#print axioms PhysicalPrimeSetupTransfer.square
