module

public import BitYPublicDrive
public import BitYFeasibleNat
public import BitYPublicFields

@[expose] public section

/-! Three binary retry quotas and a short-circuit prime interval test.
The latter has a bound independent of the proposed prime's width. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Mounted
open BitYPublic.Fields (RField)
open BitAuxiliaryPaidMounted (source next internal)
open BitAuxiliaryPaidTrial (trial)
open AuxiliaryExecutedFrame (Mode restore restoreHead)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open ReachedAuxiliarySource (inPrimeInterval)
open BitYArithmetic (primeCode primePrice prime_counted primePrice_bound)
open BitYPre (le_apply lt_apply)
variable {N tick fee Q r n p q i j k : ℕ} {a b c x y z ρ : T}
open BitYFeasible

def quotas (N d : ℕ) := T.pair (num (rawFromInverse d N))
  (.pair (num (algebraicCap N d)) (num (candidateCap N)))
def measures (s : ℕ × ℕ) := s.1.size+s.2.size
def data (s : ℕ × ℕ) := T.pair (num s.1) (num s.2)

theorem fast_quota : Fast data measures (fun s => quotas s.1 s.2) := by
  have a : Num data measures (fun s => s.1) :=
    ⟨Small.scale.mono (fun _ => Nat.le_add_right _ _),Fast.input.left⟩
  have b : Num data measures (fun s => s.2) :=
    ⟨Small.scale.mono (fun _ => Nat.le_add_left _ _),Fast.input.right⟩
  have u := (Num.const 2).pow a.size a.width
  have r : Num data measures (fun s => FifthPrintedRawQuota.repeats s.1) :=
    (((Num.const 64).mul u).mul (a.size.add (.const 1))).size
  have c := (Num.const 128).mul r
  have t := ((Num.const 4096).mul (c.add r)).mul b
  have l := ((Num.const 4096).mul b).mul r
  exact t.fast.pair (l.fast.pair c.fast)

def quotaBody := Classical.choose fast_quota
def quotaPower := Classical.choose (Classical.choose_spec (Classical.choose_spec fast_quota)).1
def quotaCost (N d : ℕ) := (N.size+d.size+2)^quotaPower
theorem quota_ok {d : ℕ} (hn : Within a ρ (num N) i) (hd : Within b ρ (num d) j) :
    Within (.app (.lam quotaBody) (.mk a b)) ρ (quotas N d) (i+j+quotaCost N d+3) := by
  have h := Classical.choose_spec (Classical.choose_spec fast_quota)
  have e := (h.2 (N,d) (.pair quotaBody ρ)).mono (Classical.choose_spec h.1 _)
  exact (Within.app .lam (hn.mk hd) e).mono (by
    change 1+(i+j+1)+quotaCost N d+1≤_
    omega)

def interval (lo hi q : T) := T.branch (.app (.app leCode q) hi) (.literal .nil)
  (.branch (.app (.app ltCode lo) q) (.literal .nil) (.app primeCode q))
def primeCost (w : ℕ) :=
  1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1) * (w+1)^8
def intervalCost (lo hi : ℕ) := 38*hi.size+38*lo.size+primeCost hi.size+80
theorem interval_ok {lo hi : ℕ} (hl : Within a ρ (num lo) i)
    (hh : Within b ρ (num hi) j) (hq : Within c ρ (num q) k) :
    Within (interval a b c) ρ (.bit (inPrimeInterval lo hi q)) (i+j+3*k+intervalCost lo hi) := by
  have h := le_apply hq hh
  have l := lt_apply hl hq
  have upper := min_le_right q.size hi.size
  have lower := min_le_left lo.size q.size
  unfold intervalCost inPrimeInterval
  by_cases top : q≤hi
  · rw [decide_eq_true top] at h
    by_cases low : lo<q
    · rw [decide_eq_true low] at l
      rw [decide_eq_true (And.intro low top),Bool.true_and]
      obtain ⟨p,hp,e⟩ := hq
      have me : primePrice q.size ≤ primeCost hi.size := by
        apply (primePrice_bound _).trans
        unfold primeCost
        gcongr
        exact Nat.size_le_size top
      exact (h.yes (l.yes (prime_counted e))).mono (by omega)
    · rw [decide_eq_false low] at l
      rw [decide_eq_false (show ¬(lo<q ∧ q≤hi) from fun h => low h.1),Bool.false_and]
      exact (h.yes (l.no .literal)).mono (by omega)
  · rw [decide_eq_false top] at h
    rw [decide_eq_false (show ¬(lo<q ∧ q≤hi) from fun h => top h.2),Bool.false_and]
    exact (h.no .literal).mono (by omega)

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.quota_ok
#print axioms BitYPublic.Mounted.interval_ok
