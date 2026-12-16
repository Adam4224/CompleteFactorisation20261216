module

public import LateInternalPhysicalExchange

@[expose] public section

/-! Astra 6.2. The physical exchange is integrated in the original
uniform prime/offset law and original incomplete coefficient tape. -/
noncomputable section
namespace LateInternalPhysicalExchangeLaw

open Filter Real Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainIncoming NativeLateMainRootTape
open FifthIncomingPublic LateInternalPhysicalIncidence LateInternalPhysicalExchange
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology

set_option maxHeartbeats 6500000
set_option maxRecDepth 19000

def fieldMean (M d : ℕ) (u : Sampler) (H : ℕ→ℕ→List (Option ℤ)→ℝ) : ℝ :=
  originalMean M (fun Q r=>SamplerTransfer.vector u.mean d (H Q r))

private theorem vectorMonoLength (u : Sampler) (d : ℕ) (f g : List (Option ℤ)→ℝ)
    (h : ∀xs, xs.length=d → f xs≤g xs) :
    SamplerTransfer.vector u.mean d f≤SamplerTransfer.vector u.mean d g := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => f (z::xs)))≤
      u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => g (z::xs)))
    exact u.mono _ _ (fun z => ih _ _ (fun xs hx => h (z::xs) (by simp [hx])))

theorem fieldMono {M d : ℕ} (u : Sampler) (F G : ℕ→ℕ→List (Option ℤ)→ℝ)
    (h : ∀Q∈fieldPrimes M,∀r∈offsets M,∀xs : List (Option ℤ),xs.length=d → F Q r xs≤G Q r xs) :
    fieldMean M d u F≤fieldMean M d u G := by
  apply originalMono
  intro Q hQ r hr
  exact vectorMonoLength u d _ _ (h Q hQ r hr)

theorem childMean {k N n : ℕ} (e P : ℕ) (u : Sampler) (bad : Bad k N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    fieldMean (M N) (n+2) u (fun Q r xs=>childTotal e P bad (f Q r) Q r xs) =
      ∑q : Child k N e,
        markedMean (q:=q.val) u (M N) f (fun Q r t xs=>
          if bad q.incoming Q r t xs then band k N e P (f Q r) Q r t xs else 0) := by
  have eq (Q r : ℕ) (xs : List (Option ℤ)) :
      childTotal e P bad (f Q r) Q r xs =
      ∑q : Child k N e,∑t : ZMod q.val,
        if marked Q r (f Q r) t xs then
          if bad q.incoming Q r t xs then band k N e P (f Q r) Q r t xs else 0
        else 0 := by
    unfold childTotal
    refine sum_congr rfl (fun q _=>sum_congr rfl (fun t _=>?_))
    by_cases a : marked Q r (f Q r) t xs <;> by_cases b : bad q.incoming Q r t xs <;> simp [a,b]
  simp_rw [fieldMean,eq,vectorSum (univ : Finset (Child k N e))]
  rw [originalSum]
  rfl

/-- The expected loss across the actual sampled parent slopes is at most
the sum of the incoming child means on the actual same-field marks. -/
theorem original {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,
    Rough N → ∀ (n e P : ℕ) {B₂ : Polynomial (ZMod 2)}
    (A : BaseFamily N n (M N) B₂) (large : 64≤N.size) (bad : Bad k N),
    let u := originalSampler k N large
    fieldMean (M N) (n+2) u (fun Q r xs=>parentTotal e P bad (A.form Q r) Q r xs) ≤
      ∑q : Child k N e,
        markedMean (q:=q.val) u (M N) A.form (fun Q r t xs=>
          if bad q.incoming Q r t xs then band k N e P (A.form Q r) Q r t xs else 0) := by
  filter_upwards [physical late] with N exchange
  intro rough n e P B₂ A large bad u
  rw [←childMean e P u bad A.form]
  exact fieldMono u _ _ (fun Q hQ r hr xs len=>exchange rough n e P A large bad Q r hQ hr xs len)

end LateInternalPhysicalExchangeLaw
