module

public import FairKalaiAttemptLaw
public import KalaiNativePrimeClock
public import NativeLiteralPrimeTest
import all FairKalaiIndex

@[expose] public section

/-! Astra 6.2. Run the thinning coin on the same cursor as the actual
prime-tested factor list. Exact finite-block output masses and their
two limits are stated on the uniform fair reader. -/
namespace FairKalaiRetention
open Finset Filter FairStoppedSuffix FairStoppedSuffix.Reader KalaiFactoredBits KalaiPhysicalFactored
open FairKalaiChain FairKalaiIndex
open scoped BigOperators Topology
open private parts from FairKalaiIndex
set_option maxHeartbeats 2200000

def thin (M b : ℕ) (xs : List ℕ) : Reader (Option (List ℕ)) :=
  (FairKalaiIndex.choose M b).bind fun z=>.done (if z.map (fun k=>decide (k<xs.prod))=some true then some xs else none)

def retain (M b t : ℕ) : Reader (Option (List ℕ)) :=
  (chain M b t 1 M).bind (fun z=>z.elim (.done none) (thin M b))

theorem length_bound (M b t a m : ℕ) (bits : List Bool) :
    bits.length ≤ (executeTape M b t a m bits).2.length + t*(b*Nat.clog 2 m) := by
  induction t generalizing a m bits with
  | zero => simp [executeTape]
  | succ t ih =>
    rw [Nat.succ_mul]
    by_cases ha : a≤M
    · simp only [executeTape,if_pos ha]
      have h:=readIndex_charge m b bits
      dsimp only at h
      have spare := Nat.zero_le (t*(b*Nat.clog 2 m))
      cases e : (readIndex m b bits).value with
      | none => dsimp only;omega
      | some k =>
        by_cases hz : k=0
        · simp only [if_pos hz];omega
        · have small : t*(b*Nat.clog 2 (k+1))≤t*(b*Nat.clog 2 m) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left b
            (Nat.clog_mono_right 2 (Nat.succ_le_of_lt (readIndex_lt m b bits e))))
          simp only [if_neg hz]
          by_cases hp : (k+1).Prime
          · by_cases hc : a*(k+1)≤M
            · simp only [if_pos hp,if_pos hc]
              have r:=ih (a*(k+1)) (k+1) (readIndex m b bits).remaining
              omega
            · simp only [if_pos hp,if_neg hc];omega
          · simp only [if_neg hp]
            have r:=ih a (k+1) (readIndex m b bits).remaining
            omega
    · simp [executeTape,ha]

theorem concrete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (M b t : ℕ) (bits : List Bool)
    (room : (t+1)*(b*Nat.clog 2 M)≤bits.length) :
    (retain M b t).read bits=some (KalaiNativePrimeClock.project
      (KalaiNativePrimeClock.retain NativeLiteralPrimeTest.constant M b t bits)) := by
  rw [KalaiNativePrimeClock.retained_eq (NativeLiteralPrimeTest.correct rh grh)]
  rw [Nat.succ_mul] at room
  simp only [retain,execute_bind,FairKalaiChain.concrete M b t 1 M bits ((Nat.le_add_right _ _).trans room),retainTape]
  have h:=length_bound M b t 1 M bits
  cases e : executeTape M b t 1 M bits with
  | mk a tail =>
    rw [e] at h
    dsimp only at h
    cases a with
    | none => rfl
    | some xs =>
      have next:=FairKalaiIndex.concrete M b tail (by omega)
      simp only [Option.elim,thin,execute_bind,next,Reader.read,←readIndex_asCoin,asCoin]

theorem mass (M b t k : ℕ) (hk : k∈Icc 1 M) :
    (retain M b t).mean (fun z=>if returnsProduct k z then 1 else 0)=
      cappedBitAttemptMass b t M 1 M k * (cappedIndexMass M b*(k:ℝ)) := by
  have hp : 0<M := (mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  let f:=fun z : Option (List ℕ)=>if returnsProduct k z then (1:ℝ) else 0
  let scale:=cappedIndexMass M b*(k:ℝ)
  have evalThin (xs : List ℕ) : (thin M b xs).mean f=f (some xs)*scale := by
    rw [thin,mean_bind,FairKalaiIndex.law M hp b]
    by_cases key : xs.prod=k
    · have term (i : ℕ) : (Reader.done (if (some i).map (fun x=>decide (x<xs.prod))=some true then some xs else none)).mean f=
          if i<k then (1:ℝ) else 0 := by
        by_cases le : i<k <;> simp [le,key,f,returnsProduct,mean]
      simp_rw [term]
      simp only [Option.map_none,Option.noConfusion,if_false,mean]
      rw [parts (mem_Icc.mp hk).2 (fun _=>1) 0]
      simp [f,scale,returnsProduct,key]
    · have term (c : Option ℕ) :
          (Reader.done (if c.map (fun x=>decide (x<xs.prod))=some true then some xs else none)).mean f=0 := by
        split <;> simp [mean,f,returnsProduct,key]
      simp only [term,Finset.sum_const_zero,mul_zero,add_zero]
      simp [f,returnsProduct,key]
  have ev (z : Option (List ℕ)) : (z.elim (.done none) (thin M b)).mean f=f z*scale := by
    cases z with
    | none => simp [f,mean,returnsProduct]
    | some xs => exact evalThin xs
  change (retain M b t).mean f=_
  rw [retain,mean_bind]
  simp_rw [ev]
  rw [mean_mul,FairKalaiAttemptLaw.original M b t 1 M k hp]

theorem limit_blocks (M t k : ℕ) (hk : k∈Icc 1 M) :
    Tendsto (fun b=>(retain M b t).mean (fun z=>if returnsProduct k z then 1 else 0))
      atTop (𝓝 (KalaiCappedDraw.retained t M k)) := by
  have hp : 0<M := (mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  simp_rw [mass M _ t k hk]
  have c := (capped_attempt_converges t M 1 M k hp).mul ((capped_index_converges M hp).mul_const (k:ℝ))
  simpa only [KalaiCappedDraw.retained,if_pos hk,div_eq_inv_mul] using c

end FairKalaiRetention
set_option linter.hashCommand false in
#print axioms FairKalaiRetention.mass
