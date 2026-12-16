module

public import BitXUncutBlocks

@[expose] public section

/-! Stability of each variable-range factor chain and its retention coin. -/
namespace BitXUncut.Blocks
open FairCursorLaw (Cursor chain pureValue)
open KalaiBinaryClassCursor (index FactorList factored)
open KalaiFactoredBits (executeTape readIndex readIndex_lt retainTape readIndex_asCoin asCoin)
open FairFactoredInterval (restrict erased)

set_option autoImplicit false
variable {B : ℕ}

theorem chain_safe (M b t a m : ℕ) (width : Nat.clog 2 m ≤ B) :
    Safe B (executeTape M b t a m) := by
  induction t generalizing a m with
  | zero => exact pure _ none
  | succ t ih =>
    by_cases ha : a≤M
    · let next : Option ℕ → Cursor (Option (List ℕ)) := fun c =>
        match c with
        | none => pureValue none
        | some k =>
          if k=0 then pureValue (some [])
          else
            let j := k+1
            if j.Prime then
              if a*j≤M then fun w =>
                let z := executeTape M b t (a*j) j w
                (z.1.map (List.cons j),z.2)
              else pureValue none
            else executeTape M b t a j
      have eq : executeTape M b (t+1) a m = chain (index m b) next := by
        funext w
        simp only [chain,index,next,executeTape,ite_eq_left ha]
        cases (readIndex m b w).value with
        | none => rfl
        | some k =>
          by_cases hz : k=0
          · simp only [ite_eq_left hz]; rfl
          by_cases hp : (k+1).Prime
          · by_cases hc : a*(k+1)≤M
            · simp only [ite_eq_right hz,ite_eq_left hp,ite_eq_left hc]
            · simp only [ite_eq_right hz,ite_eq_left hp,ite_eq_right hc]; rfl
          · simp only [ite_eq_right hz,ite_eq_right hp]
      rw [eq]
      apply seq (index_safe m b width)
      intro w
      cases e : (index m b w).1 with
      | none => exact pure _ none
      | some k =>
        have smaller := (Nat.clog_mono_right 2 (Nat.succ_le_of_lt (readIndex_lt m b w e))).trans width
        dsimp only [next]
        split
        · exact pure _ _
        split
        · split
          · exact map (ih _ _ smaller) (Option.map (List.cons _))
          · exact pure _ _
        · exact ih _ _ smaller
    · have eq : executeTape M b (t+1) a m=pureValue none := by
        funext w
        rw [executeTape,ite_eq_right ha]; rfl
      rw [eq]
      exact pure _ _

theorem retain_safe (M b t : ℕ) (width : Nat.clog 2 M ≤ B) : Safe B (retainTape M b t) := by
  let keep (xs : List ℕ) (z : Option ℕ) :=
    if z.map (fun k=>decide (k<xs.prod))=some true then some xs else none
  let next : Option (List ℕ) → Cursor (Option (List ℕ)) := fun z =>
    z.elim (pureValue none) (fun xs w => (keep xs (index M b w).1,(index M b w).2))
  have eq : retainTape M b t = chain (executeTape M b t 1 M) next := by
    funext w
    unfold retainTape chain
    cases e : executeTape M b t 1 M w with
    | mk z rest =>
      cases z with
      | none => rfl
      | some xs => simp only [←readIndex_asCoin,asCoin]; rfl
  rw [eq]
  apply seq (chain_safe M b t 1 M width)
  intro w
  cases (executeTape M b t 1 M w).1 with
  | none => exact pure _ _
  | some xs => exact map (index_safe M b width) (keep xs)

theorem factored_safe (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lo M b t : ℕ) (width : Nat.clog 2 M ≤ B) : Safe B (factored rh grh lo M b t) := by
  have inj : Function.Injective FactorList.values := by
    intro x y eq
    cases x
    cases y
    cases eq
    rfl
  apply pull (Option.map FactorList.values) (Option.map_injective inj)
  have eq : (fun w => erased (factored rh grh lo M b t w)) =
      fun w => (restrict lo (retainTape M b t w).1,(retainTape M b t w).2) := by
    funext w
    rw [←KalaiNativePrimeClock.retained_eq (NativeLiteralPrimeTest.correct rh grh)]
    unfold factored erased KalaiNativePrimeClock.project
    dsimp only
    split <;> rename_i e
    · simp [e,restrict]
    · rename_i fs
      by_cases good : lo≤fs.prod <;> simp [e,restrict,good]
  change Safe B (fun w => erased (factored rh grh lo M b t w))
  rw [eq]
  exact map (retain_safe M b t width) (restrict lo)

end BitXUncut.Blocks

set_option linter.hashCommand false in
#print axioms BitXUncut.Blocks.factored_safe
