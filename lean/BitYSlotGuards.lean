module

public import BitYSlotAction
public import BitYGuardCost

@[expose] public section

/-! Force the half and endpoint guards in chronological order. The installed
option eliminator forces its default even on the factor branch. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild
open BitYSparseCode (idx push)
open BitXCode (index)
open BitYGuarded (result checkCost guard_apply)
open BitYPrivate (pairCodeTree)
open PrivateCanonicalProduct (PairCode)
open KalaiClassLaw (Reduced)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 8300000

noncomputable def protect (h r : T) :=
  (((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app
    (index 2)).lam.lam.lam.app (index 2)).app ((index 0).app YPrograms.code.Unit.unit)).app
    ((index 2).app (index 0)).lam).lam.lam.lam.app h).app
    ((T.tag 0).literal.mk ((index 0).mk T.nil.literal)).lam).app r.lam)

noncomputable def reduceCall := (((YPrograms.code.PrivateCanonicalProduct.PairCode.reduce.app
  (index 3)).app (index 2)).app (index 1))

noncomputable def next := body.right.right.right
noncomputable def second := next.right.left.right
noncomputable def acceptRow := second.right.right.right

noncomputable def testHalf := ((YPrograms.code.PrivateChronological.guard.app (index 3)).app
  ((index 0).fst.lam.app (index 0)))
noncomputable def testEnd := ((YPrograms.code.PrivateChronological.guard.app (index 5)).app
  ((index 0).fst.lam.app (T.arg.fst.lam.app (index 0))))

theorem first_eq : body = protect testHalf next := rfl
theorem next_eq : next = T.app second.lam reduceCall := rfl
theorem second_eq : second = protect testEnd acceptRow := rfl

variable {N K j i : ℕ} {x p r ρ v t : T}
theorem pass (h : Within p ρ .nil i) (u : Within r (push .nil r ρ) v j) :
    Within (protect p r) ρ v (i+j+500) := by
  have q := within_eval% (protect p r) at ρ using [h,u]
  exact q.mono (by omega)

theorem halt (h : Within p ρ (.pair x .nil) i) (u : Within r (push .nil r ρ) v j) :
    Within (protect p r) ρ (recoded 0 x) (i+j+500) := by
  have q := within_eval% (protect p r) at ρ using [h,u]
  exact q.mono (by omega)

theorem test {a : ℕ} (h : Within p ρ (result a N) i) (go : Within r (push .nil r ρ) v K) :
    Within (protect p r) ρ (if a.gcd N=1 then v else recoded 0 (num (a.gcd N))) (i+K+500) := by
  by_cases c : a.gcd N=1
  · rw [result,ite_eq_left c] at h
    rw [ite_eq_left c]
    exact pass h go
  · rw [result,ite_eq_right c] at h
    rw [ite_eq_right c]
    exact halt h go

theorem guards (I J : Reduced N)
    (go : Within next (push .nil next (inside ρ N (pairCodeTree (.ofAccepted I)) (pairCodeTree (.ofAccepted J)))) v K) :
    Within body (inside ρ N (pairCodeTree (.ofAccepted I)) (pairCodeTree (.ofAccepted J)))
      (if J.a.gcd N=1 then v else recoded 0 (num (J.a.gcd N))) (K+checkCost J.a N+600) := by
  let z := inside ρ N (pairCodeTree (.ofAccepted I)) (pairCodeTree (.ofAccepted J))
  have h : Within ((index 0).fst.lam.app (index 0)) z (num J.a) 7 :=
    Within.app .lam .arg Within.arg.left
  rw [first_eq]
  exact (test (guard_apply (idx 3 (num N) (env:=z) rfl) h) go).mono (by omega)
end
end BitYSlotControl
#print axioms BitYSlotControl.guards
