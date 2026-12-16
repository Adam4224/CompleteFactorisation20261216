module

public import BitYRetain

@[expose] public section

/-! Endpoint and list bounds for the exact emitted draw. -/
noncomputable section
namespace BitYRetain
open BitXCode BitYCost BitYPre
open BitXCode (index)
open KalaiBinaryClassCursor (FactorList factored)
open KalaiFactoredBits (executeTape readIndex readIndex_lt retainTape readIndex_asCoin asCoin)
open BitYClassIndex (draw)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {M m lo b t a j k u i l : ℕ} {ρ x y z : T} {w : List Bool}

theorem product_chain (M b t a m : ℕ) (w : List Bool) (ps : List ℕ)
    (hit : (executeTape M b t a m w).1=some ps) :
    a*ps.prod≤M ∧ ps.length≤t := by
  induction t generalizing a m w ps with
  | zero => simp [executeTape] at hit
  | succ t ih =>
    rw [executeTape] at hit
    split at hit
    · rename_i fit
      dsimp only at hit
      cases h : (readIndex m b w).value with
      | none => simp [h] at hit
      | some k =>
        rw [h] at hit
        dsimp only at hit
        split at hit
        · cases hit
          simp [fit]
        split at hit
        · split at hit
          · obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp hit
            obtain ⟨u,v⟩ := ih _ _ _ _ hx
            exact ⟨by rw [List.prod_cons,←Nat.mul_assoc]; exact u,Nat.succ_le_succ v⟩
          · contradiction
        · obtain ⟨u,v⟩ := ih _ _ _ _ hit
          exact ⟨u,v.trans (Nat.le_succ _)⟩
    · contradiction

theorem bounds {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {p : FactorList}
    (hit : (factored rh grh lo M b t w).1=some p) :
    p.values.prod≤M ∧ p.values.length≤t := by
  have e := congrArg Prod.fst (agree rh grh lo M b t w)
  change (factored rh grh lo M b t w).1.map FactorList.values = _ at e
  rw [hit,Option.map_some] at e
  cases h : executeTape M b t 1 M w with
  | mk z tail =>
    rw [h] at e
    cases z with
    | none => contradiction
    | some ps =>
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp e.symm
      change ps=p.values at eq
      subst ps
      have q := product_chain M b t 1 M w p.values (by rw [h])
      simpa only [one_mul] using q

end BitYRetain
#print axioms BitYRetain.bounds
