module

public import BitYSlotGuards
public import BitYSlotScalar

@[expose] public section

/-! Charge the endpoint guard and scalar even if the match discards
the row. Both gcd guards are accounted for on every reduced input. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild
open BitYSparseCode (idx push)
open BitXCode (index)
open BitYGuarded (checkCost guard_apply)
open BitYPrivate (pairCodeTree rowTree)
open BitYRetainGauss (vector)
open PrivateCanonicalProduct (PairCode)
open KalaiClassLaw (Reduced disc)
open PrivateChronological (readScalar)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 8500000

variable {N K : ℕ} (I J : Reduced N) (ρ : T)
def output := PairCode.reduce (disc N) (.ofAccepted I) (.ofAccepted J)
def coded :=
  let o := output I J
  T.pair (pairCodeTree o.1) (.pair (vector o.2.1) (vector o.2.2))

def record : PrivateChronological.Row N :=
  let o := output I J
  ⟨o.1,readScalar N J.a o.2.1 o.2.2⟩

noncomputable def atHalf :=
  push .nil next (inside ρ N (pairCodeTree (.ofAccepted I)) (pairCodeTree (.ofAccepted J)))

noncomputable def atEnd := push (coded I J) second (atHalf I J ρ)

theorem accept :
    Within acceptRow (push .nil acceptRow (atEnd I J ρ))
      (recoded 1 (rowTree (record I J))) (scalarFee N+200) := by
  let q := push .nil acceptRow (atEnd I J ρ)
  have n := idx 6 (num N) (env:=q) rfl
  have d := idx 5 (integer (disc N)) (env:=q) rfl
  have j := idx 3 (pairCodeTree (.ofAccepted J)) (env:=q) rfl
  have o := idx 1 (coded I J) (env:=q) rfl
  have a := Within.app .lam o Within.arg.left
  have z := Within.app .lam o Within.arg.right
  have s := scalar_run I J n (Within.app .lam j Within.arg.left) d
    (Within.app .lam z Within.arg.left) (Within.app .lam z Within.arg.right)
  exact (Within.mk .literal ((a.mk (s.mk .literal)).mk .literal)).mono (by omega)

def selectedRow :=
  let a := (output I J).1.a
  if a.gcd N=1 then recoded 1 (rowTree (record I J)) else recoded 0 (num (a.gcd N))

theorem endpoint :
    Within second (atEnd I J ρ) (selectedRow I J)
      (checkCost (output I J).1.a N+scalarFee N+800) := by
  let e := atEnd I J ρ
  have n := idx 5 (num N) (env:=e) rfl
  have o := idx 0 (coded I J) (env:=e) rfl
  have x : Within ((index 0).fst.lam.app (T.arg.fst.lam.app (index 0))) e
      (num (output I J).1.a) 12 := Within.app .lam (.app .lam o Within.arg.left) Within.arg.left
  rw [second_eq]
  exact (test (guard_apply n x) (accept I J ρ)).mono (by omega)

theorem complete (r : Within reduceCall (atHalf I J ρ) (coded I J) K) :
    Within body (inside ρ N (pairCodeTree (.ofAccepted I)) (pairCodeTree (.ofAccepted J)))
      (outcome (PrivateChronological.step N (.ofAccepted I) (.ofAccepted J)))
      (K+checkCost J.a N+checkCost (output I J).1.a N+scalarFee N+1500) := by
  have t : Within next (atHalf I J ρ) (selectedRow I J)
      (K+checkCost (output I J).1.a N+scalarFee N+810) := by
    rw [next_eq]
    exact (Within.app .lam r (endpoint I J ρ)).mono (by omega)
  have h := guards I J t
  have same : outcome (PrivateChronological.step N (.ofAccepted I) (.ofAccepted J)) =
      if J.a.gcd N=1 then selectedRow I J else recoded 0 (num (J.a.gcd N)) := by
    by_cases g : J.a.gcd N=1
    · by_cases eq : (PairCode.reduce (disc N) (.ofAccepted I) (.ofAccepted J)).1.a.gcd N=1
      · simp only [PrivateChronological.step,PrivateChronological.stepCore,PrivateChronological.guard,
          show (PairCode.ofAccepted J).a = J.a from rfl,ite_eq_left g,selectedRow,output,ite_eq_left eq]
        exact (ite_eq_left eq).symm
      · simp only [PrivateChronological.step,PrivateChronological.stepCore,PrivateChronological.guard,
          show (PairCode.ofAccepted J).a = J.a from rfl,ite_eq_left g,selectedRow,output,ite_eq_right eq]
        exact (ite_eq_right eq).symm
    · simp only [PrivateChronological.step,PrivateChronological.stepCore,PrivateChronological.guard,
        show (PairCode.ofAccepted J).a = J.a from rfl,ite_eq_right g]
      rfl
  rw [same]
  exact h.mono (by omega)
end
end BitYSlotControl
#print axioms BitYSlotControl.complete
