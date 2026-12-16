module

public import BitYRetainThinning
public import BitYClassBands

@[expose] public section

/-! The concrete thinning test charges the arithmetic continuation
only when the finite draw is below the first band product. -/
noncomputable section
namespace BitYRetainProduct
open BitXCode BitYCost
open BitXCode (index)
open BitYClassInner (Job)
open BitYClassBox (test Factors)
open KalaiOuterAcceptance (scale)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

noncomputable def yes := test.right.right.right

theorem yes_eq : yes =
  (((((((((YPrograms.code.KalaiCarriedFactors.runFactored.app (index 8)).app ((index
    0).fst.lam.app (index 3))).app ((index 0).fst.lam.app (index 2))).app ((index 0).fst.lam.app (index
    1))).app T.nil.literal).app T.nil.literal).app T.nil.literal).app ((index 0).fst.lam.app (index
    4))).app ((index 0).snd.snd.snd.fst.lam.app (index 4))) := rfl

theorem shape : test = T.branch guard failure yes := rfl

variable {a K N : ℕ} {ρ d : T}

theorem test_job (r : Within (index 0) ρ (num a) 2) (w : a.size ≤ scale N+2)
    (ok : Factors N d) (x : Within (index 3) ρ d 8) (go : Job yes ρ K) :
    Job test ρ (K+productFee (scale N+2)) := by
  obtain ⟨ps,rfl,v,b⟩ := ok
  have h := Nat.size_le_size b
  rw [Nat.size_pow] at h
  rw [shape]
  exact thinning r w v h x (fun _=>go)

end BitYRetainProduct
#print axioms BitYRetainProduct.test_job
