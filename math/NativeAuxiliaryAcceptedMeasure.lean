module

public import PhysicalAuxiliaryCountLaw
public import PhysicalAcceptedGlobalBound
public import AuxiliaryObservedHalfTail

@[expose] public section

/-! Astra 6.2. Form the normalized joint auxiliary law from its exact
rational labels and local tapes. The finite comparison is valid for a
field guard depending on the same raw tape as the count. -/
noncomputable section
namespace NativeAuxiliaryAcceptedMeasure
open Finset FiniteExpectation OriginalFieldLaw FifthIncoming
open AuxiliaryTaggedEnergy AuxiliaryOriginalMoment
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000

abbrev Address (q : ℕ) := Σ _ : ℕ, ℕ×ZMod q

def addresses (q M : ℕ) [NeZero q] : Finset (Address q) :=
  (fieldPrimes M).sigma (fun Q=>labels q M Q)

theorem addresses_mem {q M : ℕ} [NeZero q] (z : Address q) :
    z∈addresses q M ↔ z.1∈fieldPrimes M ∧ z.2∈labels q M z.1 := mem_sigma

theorem addresses_sum {q M : ℕ} [NeZero q] (F : Address q→ℝ) :
    (∑z∈addresses q M,F z)=∑Q∈fieldPrimes M,∑t∈labels q M Q,F ⟨Q,t⟩ := by
  rw [addresses,sum_sigma]

def rationals (q M : ℕ) [NeZero q] (W : ℕ→(ℕ×ZMod q)→ℝ)
    (nonneg : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤W Q t)
    (env : 0<envSize M) (wp : 0<avg q M W) : Law (Address q) :=
  Law.normalized (addresses q M) (fun z=>W z.1 z.2)
    (fun _ h=>nonneg _ (mem_sigma.mp h).1 _ (mem_sigma.mp h).2)
    (by
      rw [addresses_sum]
      have z := (lt_div_iff₀ (mul_pos env (Nat.cast_pos.mpr (NeZero.pos q)))).mp wp
      rwa [zero_mul] at z)

theorem rationalMean {q M : ℕ} [NeZero q] (W : ℕ→(ℕ×ZMod q)→ℝ)
    (nonneg : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤W Q t)
    (env : 0<envSize M) (wp : 0<avg q M W) (F : Address q→ℝ) :
    (rationals q M W nonneg env wp).mean F=
      avg q M (fun Q t=>W Q t*F ⟨Q,t⟩)/avg q M W := by
  let T := ∑z∈addresses q M,W z.1 z.2
  change (∑z∈addresses q M,(W z.1 z.2/T)*F z)=_
  simp only [div_mul_eq_mul_div,←sum_div]
  rw [addresses_sum]
  have raw : T=∑Q∈fieldPrimes M,∑t∈labels q M Q,W Q t := addresses_sum _
  rw [raw]
  unfold avg
  have ep := (mul_pos env (Nat.cast_pos.mpr (NeZero.pos q))).ne'
  rw [div_div_div_cancel_right₀ ep]

abbrev Joint {q : ℕ} (X : Type*) := Tape (Address q) X

theorem jointMean {q M : ℕ} [NeZero q] {Ω : Type*}
    (W : ℕ→(ℕ×ZMod q)→ℝ)
    (nonneg : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤W Q t)
    (env : 0<envSize M) (wp : 0<avg q M W)
    (P : Address q→Law Ω) (F : Joint Ω→ℝ) :
    (joint (rationals q M W nonneg env wp) P).mean F=
      avg q M (fun Q t=>W Q t*(P ⟨Q,t⟩).mean (fun x=>F ⟨⟨Q,t⟩,x⟩))/avg q M W := by
  rw [OriginalFieldLaw.jointMean,rationalMean]

private theorem young (z t : ℝ) (tp : 0<t) : z≤(1/(4*t))*z^2+t := by
  apply (mul_le_mul_iff_left₀ (show 0<4*t by positivity)).mp
  have eq : (1/(4*t)*z^2+t)*(4*t)=z^2+4*t^2:=by field_simp
  rw [eq]
  nlinarith only [sq_nonneg (z-2*t)]

/-- A bound on the full original-law positive second moment suffices
to control the mean lost on the actual field guard. -/
theorem relative {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ) {C : ℝ} (cp : 0<C)
    (mp : 0<P.mean Z) (sec : P.mean (fun x=>(Z x)^2)/(P.mean Z)^2≤C)
    (small : P.prob (fun x=>¬A x)≤1/(4*C)) :
    0<P.prob A ∧ P.mean Z/2≤P.prob A*(conditioned P A).mean Z ∧
    0<(conditioned P A).mean Z ∧
    (conditioned P A).mean (fun x=>(Z x)^2)/((conditioned P A).mean Z)^2≤4*C := by
  let μ := P.mean Z
  let t := C*μ
  let u := P.prob A
  let L := P.prob (fun x=>¬A x)
  let B := P.mean (fun x=>(Z x)^2)
  let x := P.mean (keep A Z)
  let x' := P.mean (keep (fun y=>¬A y) Z)
  have ta : 0<t := mul_pos cp mp
  have bv : B≤C*μ^2 := (div_le_iff₀ (sq_pos_of_pos mp)).mp sec
  have lv : L≤1/(4*C) := small
  have budget : x'≤μ/2 := by
    have a : x'≤P.mean (fun z=>(1/(4*t))*(Z z)^2+t*(if A z then 0 else 1)) := by
      apply P.mono
      intro z _ 
      by_cases h : A z
      · simp only [keep,not_not.mpr h,if_false,if_pos h,mul_zero,add_zero]
        positivity
      · simpa [keep,h] using young (Z z) t ta
    have con : P.mean (fun z=>if A z then (0:ℝ) else 1)=L := by
      apply P.congr
      intro z _
      by_cases h : A z <;> simp [L,Law.prob,h]
    rw [P.mean_add,P.mean_scale,P.mean_scale,con] at a
    change x'≤(1/(4*t))*B+t*L at a
    exact a.trans ((add_le_add (mul_le_mul_of_nonneg_left bv (by positivity))
      (mul_le_mul_of_nonneg_left lv ta.le)).trans_eq (by dsimp only [t];field_simp [cp.ne',mp.ne'];ring))
  have sum : x+x'=μ := by
    rw [←P.mean_add]
    apply P.congr
    intro z _
    by_cases h : A z <;> simp [keep,h]
  have xlo : μ/2≤x := by linarith only [budget,sum]
  have xx : u*(conditioned P A).mean Z=x := conditionalIntegral P A Z
  have xpos : 0<x := (half_pos mp).trans_le xlo
  have cmp : u+L=1 := AcceptedCountTransfer.complement P A
  have ua : 0<u := by
    have u0 : 0≤u := P.mean_nonneg (fun _ _=>by split <;> norm_num)
    by_contra! notpos
    have z := le_antisymm notpos u0
    rw [z,zero_mul] at xx
    exact xpos.ne' xx.symm
  have u1 : u≤1 := by
    have L0 : 0≤L := P.mean_nonneg (fun _ _=>by split <;> norm_num)
    linarith only [cmp,L0]
  have am : 0<(conditioned P A).mean Z := pos_of_mul_pos_right (xx.symm ▸ xpos) ua.le
  have sv := AcceptedCountTransfer.square_restriction P A Z
  let m := (conditioned P A).mean Z
  have mpos : 0<m := am
  have bm : 0≤B := P.mean_nonneg (fun _ _=>sq_nonneg _)
  have xp2 := pow_le_pow_left₀ (half_pos mp).le xlo 2
  have bound : u^2*(conditioned P A).mean (fun z=>(Z z)^2)≤4*C*x^2 := calc
    _ = u*(u*(conditioned P A).mean (fun z=>(Z z)^2)) := by ring
    _ ≤ u*B := mul_le_mul_of_nonneg_left sv ua.le
    _ ≤ B := mul_le_of_le_one_left bm u1
    _ ≤ C*μ^2 := bv
    _ = (4*C)*(μ/2)^2 := by ring
    _ ≤ (4*C)*x^2 := mul_le_mul_of_nonneg_left xp2 (by positivity)
  refine ⟨ua,xx.symm ▸ xlo,am,?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos mpos)).mpr
  rw [←xx,mul_pow] at bound
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ua)).mp
  calc u^2*(conditioned P A).mean (fun z=>(Z z)^2)≤4*C*(u^2*m^2) := bound
       _ = _ := by ring

end NativeAuxiliaryAcceptedMeasure
