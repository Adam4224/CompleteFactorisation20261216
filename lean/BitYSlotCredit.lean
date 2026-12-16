module

public import BitYSlotJump
public import BitYRetainOperation

@[expose] public section

/-! The reached endpoint is coprime and small on every admitted input.
Each paid reply gives back only the credit carried by its new counters. -/
namespace BitYSlotControl
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000
variable {x y z ρ f w u v r b c t d g a p e cap : T} {i j k l K n : ℕ}
open BitYPrivate (rowTree pairCodeTree)
open KalaiClassLaw (Reduced disc)
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (Row Slot)
variable {N M P A D R W B : ℕ}

theorem valid_row (I J : Reduced N) (big : 4≤N) {r : Row N}
    (hit : PrivateChronological.step N (.ofAccepted I) (.ofAccepted J) = .accepted r) :
    0<r.endpoint.a ∧ r.endpoint.a≤N ∧ r.endpoint.a.gcd N=1 := by
  have hp : 0<N := by omega
  let _ := MainFivePrivateClasses.quadraticDomain hp
  have neg : disc N < 0 := by unfold disc; omega
  obtain ⟨K,eq,_⟩ := PrivateCanonicalProduct.exactEndpoint neg I J
  have small := K.leading_square_bound (N:=N)
  have kn : K.a≤N := by nlinarith
  unfold PrivateChronological.step PrivateChronological.stepCore at hit
  dsimp only at hit
  rw [eq] at hit
  by_cases h : (PairCode.ofAccepted K).a.gcd N = 1
  · rw [show PrivateChronological.guard N (PairCode.ofAccepted K).a = none by
          simp [PrivateChronological.guard,h]] at hit
    cases h₁ : PrivateChronological.guard N (PairCode.ofAccepted J).a <;> rw [h₁] at hit <;> cases hit
    exact ⟨K.positive,kn,h⟩
  · rw [show PrivateChronological.guard N (PairCode.ofAccepted K).a = some ((PairCode.ofAccepted K).a.gcd N) by
          simp [PrivateChronological.guard,h]] at hit
    cases h₁ : PrivateChronological.guard N (PairCode.ofAccepted J).a <;> rw [h₁] at hit <;> cases hit

theorem queried (h : Serves g b c x w y K)
    (a : Within (index 16) ρ g 34) (s : Within (index 7) ρ b 16)
    (m : Within (index 6) ρ c 14) (o : Within (index 0) ρ r 2)
    (l : r.left.left=x) : ∃ v i j, Within query ρ v i ∧ Call v w y j ∧ i+j≤K+100 := by
  obtain ⟨_,_,_,_,_,_,_,p,q,t,u,e⟩ := h
  subst x
  have z := Within.app .lam (Within.app .lam o Within.arg.fst) Within.arg.fst
  have v := t.run (q.run (p.run a s) m) z
  exact ⟨_,_,_,v,u,by omega⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.valid_row
