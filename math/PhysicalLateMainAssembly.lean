module

public import PhysicalLateMainObservation
public import PhysicalLateMainDensityTail
public import PhysicalRationalNonunit

@[expose] public section

/-! Astra 6.2. Raw mass, the field-prime guard, and assembly of the observed source count on the very same marked word. -/
noncomputable section
namespace PhysicalLateMainAssembly
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape
open FifthIncomingPublic (markedMean)
open PhysicalLateCountArithmetic (exceeds)
open PhysicalLateAuxiliaryProxyTail (fail)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def nonunit (N Q : ℕ) : ℝ := if IsUnit (Q:ZMod N) then 0 else 1

private theorem slope {q M : ℕ} [NeZero q] (F : ℕ→ℝ) (nn : ∀Q,0≤F Q) :
    FifthChildRationalGrid.markedMean q M (fun Q _ _=>F Q)≤originalMean M (fun Q _=>F Q) := by
  unfold FifthChildRationalGrid.markedMean
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))).mpr
  rw [mul_comm,←originalScale]
  apply originalMono
  intro Q _ r _
  have h := sum_le_sum (s:=univ) (fun s (_ : s∈(univ : Finset (ZMod q))) =>
      show (if admissible q Q r s then F Q else 0)≤F Q by split <;> first | rfl | exact nn Q)
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] using h

theorem denominator {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀n,n+2=mainDegree N → ∀q : Incoming k N,∀(large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    markedMean (originalSampler k N large) (M N) f (fun Q _ (_ : ZMod q.val) _=>nonunit N Q)≤3*(D N)^(-7*B N) := by
  filter_upwards [NativeLateMainMark.original late rh,PhysicalRationalNonunit.original rh 1 zero_lt_one,
    OriginalWeightedExcess.exponentialReserve 7 0 1 (by norm_num) (by norm_num) zero_lt_one] with N marks bad reserve
  intro n deg q large f
  have z (Q : ℕ) : 0≤nonunit N Q:=by unfold nonunit;split <;> norm_num
  have h:=(marks n deg q large f).2.2 (fun Q _ _=>nonunit N Q) (fun Q _ _ _ _ _=>z Q)
  have b : originalMean (M N) (fun Q _=>nonunit N Q)≤(D N)^(-7*B N):=by
    exact bad.trans (by simpa only [one_mul,neg_one_mul,add_zero,neg_mul] using reserve)
  exact h.trans (mul_le_mul_of_nonneg_left ((slope (q:=q.val) (nonunit N) z).trans b) (by norm_num))

theorem tagRange {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → 2*lowEdge s≤2^topBits N := by
  filter_upwards [MainRoutedSchedule.windowBounds,actualBands late] with N win bands
  intro i s hs
  have h := (bands i s hs).routeLow
  have one : 1≤s:=by
    by_contra! fail
    have eq : s=0:=by omega
    rw [eq] at h
    exact (not_lt.mpr (Nat.succ_le_of_lt (Nat.pow_pos (by decide) : 0<childCeiling k N i))) h
  have lim := (win i s hs).2
  have frac := mul_le_mul_of_nonneg_right (MainRoutedSchedule.xfracRange i).2 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
  have stop : s≤topBits N:=by exact_mod_cast (show (s:ℝ)≤topBits N by linarith only [lim,frac,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)])
  rw [lowEdge,mul_comm,←pow_succ,Nat.sub_add_cancel one]
  exact Nat.pow_le_pow_right (by decide) stop

abbrev Word (q : ℕ):=ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ

theorem bookkeeping {N n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form n)
    (c : ℝ) (cp : 0<c) (b : ℕ→ℝ) (bound : ∀Q∈fieldPrimes M,0≤b Q ∧ b Q≤2)
    (Z U S T : Word q) (matchWord : ∀Q∈fieldPrimes M,∀r∈offsets M,∀t xs,xs.length=n →
      FifthIncomingPublic.marked Q r (f Q r) t xs →
      Z Q r t xs=if IsUnit (Q:ZMod N) then U Q r t xs+T Q r t xs else 0) :
    let ν:=markedMean u M f (q:=q)
    let bad:=fun Q (_ : ℕ) (_ : ZMod q) (_ : List (Option ℤ))=>nonunit N Q
    let residual:=fun Q r t xs=>(T Q r t xs)^2
    let delta:=fun Q r t xs=>(U Q r t xs-S Q r t xs)^2
    let density:=fun Q r t xs=>(S Q r t xs-c*b Q)^2
    let tail:=fun Q r t xs=>exceeds (c/20) (Z Q r t xs-c*b Q)
    ν (fun Q r t xs=>(Z Q r t xs-c*b Q)^2) ≤
      3*(ν delta+ν residual+ν density)+4*c^2*ν bad ∧
    ν tail ≤ ν (fun Q r t xs=>exceeds (1/100) (S Q r t xs/c-b Q))+
      ν (fun Q r t xs=>fail (S Q r t xs) (U Q r t xs))+(65536/c^2)*ν residual+ν bad:=by
  intro ν bad residual delta density tail
  have z (v x : ℝ) : 0≤exceeds v x:=by unfold exceeds;split <;> norm_num
  have p (v x : ℝ) : 0≤fail v x:=by unfold fail;split <;> norm_num
  have energy:=MainRoutedEarlyExcess.orderedCompleteLength u M f (fun Q r t xs=>(Z Q r t xs-c*b Q)^2)
    (fun Q r t xs=>3*(delta Q r t xs+residual Q r t xs+density Q r t xs)+(4*c^2)*bad Q r t xs) (by
      intro Q hQ r hr t xs len hit
      rw [matchWord Q hQ r hr t xs len hit]
      dsimp only [delta,residual,density,bad,nonunit]
      split
      · simp only [mul_zero,add_zero]
        let u:=U Q r t xs
        let s:=S Q r t xs
        let h:=T Q r t xs
        let a:=c*b Q
        change (u+h-a)^2≤3*((u-s)^2+h^2+(s-a)^2)
        nlinarith only [sq_nonneg ((u-s)-h),sq_nonneg (h-(s-a)),sq_nonneg ((s-a)-(u-s))]
      · simp only [zero_sub,neg_sq,mul_one]
        have h:=pow_le_pow_left₀ (bound Q hQ).1 (bound Q hQ).2 2
        have y:=mul_le_mul_of_nonneg_left h (sq_nonneg c)
        rw [mul_pow]
        linarith only [y,sq_nonneg (U Q r t xs-S Q r t xs),sq_nonneg (T Q r t xs),sq_nonneg (S Q r t xs-c*b Q)])
  rw [FifthIncomingPublic.addOnMarks,FifthIncomingPublic.scaleOnMarks,FifthIncomingPublic.addOnMarks,
    FifthIncomingPublic.addOnMarks,FifthIncomingPublic.scaleOnMarks] at energy
  refine ⟨energy,?_⟩
  have cost:=MainRoutedEarlyExcess.orderedCompleteLength u M f tail
    (fun Q r t xs=>exceeds (1/100) (S Q r t xs/c-b Q)+fail (S Q r t xs) (U Q r t xs)+
      (65536/c^2)*residual Q r t xs+bad Q r t xs) (by
      intro Q hQ r hr t xs len hit
      dsimp only [tail,bad,nonunit,residual]
      rw [matchWord Q hQ r hr t xs len hit]
      split
      · rw [add_zero]
        have out:=PhysicalLateCountArithmetic.threshold (Z:=U Q r t xs+T Q r t xs) (S:=S Q r t xs) cp (bound Q hQ).2 rfl
        exact out.trans_eq (by ring)
      · have hi : exceeds (c/20) (0-c*b Q)≤1:=by unfold exceeds;split <;> norm_num
        have y:=mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤65536) (sq_nonneg c)) (sq_nonneg (T Q r t xs))
        linarith only [hi,y,z (1/100) (S Q r t xs/c-b Q),p (S Q r t xs) (U Q r t xs)])
  rw [FifthIncomingPublic.addOnMarks,FifthIncomingPublic.addOnMarks,FifthIncomingPublic.addOnMarks,
    FifthIncomingPublic.scaleOnMarks] at cost
  exact cost
end PhysicalLateMainAssembly
#print axioms PhysicalLateMainAssembly.denominator
#print axioms PhysicalLateMainAssembly.bookkeeping
