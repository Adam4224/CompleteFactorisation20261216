module

public import BitYSlotEndpoint
public import BitYRetainPairRate

@[expose] public section

/-! Assemble the bound for the operation executed on a newly drawn
class. The compiler binding for pair reduction is the only premise
besides the ordinary context projections. -/
namespace BitYSlotControl
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYGuarded (discFee checkCost pairOf)
open BitYPrivate (pairCodeTree)
open BitYRetainGauss (width)
open BitYBackend (Rate)
open KalaiClassLaw (Reduced disc)
open PrivateCanonicalProduct (PairCode)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 8500000

def Installed : Prop :=
  YPrograms.code.PrivateCanonicalProduct.PairCode.reduce = BitYGauss.code

def guardFee (N : ℕ) :=
  let m := width N
  2*((m+m+1)*BitYArithmetic.gcdStepCost m+20)+500

def operationFee (N : ℕ) :=
  BitYGauss.price N + guardFee N + guardFee N + scalarFee N +
    discFee N + discFee N + 2000

variable {N : ℕ} (I J : Reduced N) {ρ u : T}

theorem guard_bound {a : ℕ} (h : a.size ≤ width N) :
    checkCost a N ≤ guardFee N := by
  have b : N.size ≤ width N := by unfold width; omega
  have t : max a.size N.size ≤ width N := max_le h b
  unfold guardFee checkCost BitYArithmetic.gcdCost BitYArithmetic.gcdStepCost
  dsimp only
  gcongr

theorem paid_reduce (installed : Installed) (ρ : T) :
    Within reduceCall (atHalf I J ρ) (coded I J) (BitYGauss.price N+18) := by
  let e := atHalf I J ρ
  have d := idx 3 (integer (disc N)) (env:=e) rfl
  have a := idx 2 (pairCodeTree (.ofAccepted I)) (env:=e) rfl
  have b := idx 1 (pairCodeTree (.ofAccepted J)) (env:=e) rfl
  unfold reduceCall
  unfold Installed at installed
  rw [installed]
  exact (BitYGauss.applied I J d a b).mono (by omega)

theorem paid_operation (installed : Installed)
    (hn : Within (index 35) ρ (num N) 72)
    (hp : Within (index 13) ρ (pairCodeTree (.ofAccepted I)) 28)
    (hu : Within (index 0) ρ u 2)
    (eq : pairOf u = pairCodeTree (.ofAccepted J)) :
    Within operation ρ (outcome (PrivateChronological.step N (.ofAccepted I) (.ofAccepted J)))
      (operationFee N) := by
  have h := complete I J ρ (paid_reduce I J installed ρ)
  rw [←eq] at h
  have a := (BitYGauss.fields J).1
  have b := guard_bound (a:=J.a) (N:=N) (by unfold width; omega)
  have c := guard_bound (a:=(output I J).1.a) (N:=N) (BitYRetainGauss.endpoint I J).1
  exact (computed hn hp hu h).mono (by unfold operationFee; omega)

theorem paid_draw (installed : Installed) (hn : Within (index 35) ρ (num N) 72)
    (hp : Within (index 13) ρ (pairCodeTree (.ofAccepted I)) 28)
    (hu : Within (index 0) ρ u 2) (ans : BitYClassRetry.answer J u) :
    Within operation ρ (outcome (PrivateChronological.step N (.ofAccepted I) (.ofAccepted J)))
      (operationFee N) := by
  refine paid_operation I J installed hn hp hu ?_
  unfold pairOf
  rw [ans.1,ans.2]
  rfl

theorem operation_rate {X : ℕ → Type} :
    Rate (X:=X) 0 (fun N _ => operationFee N) := by
  have c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have m := ((c 5).left b).add (c 18)
  have step := (m.left (((c 159).left m).add (c 192))).add (c 48)
  have g := ((c 2).left ((((m.add m).add (c 1)).left step).add (c 20))).add (c 500)
  have d := ((c 200).left b).add (c 600)
  exact ((((((BitYGauss.price_rate.add g).add g).add scalar_rate).add d).add d).add (c 2000))

end
end BitYSlotControl
#print axioms BitYSlotControl.paid_draw
#print axioms BitYSlotControl.operation_rate
