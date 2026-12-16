module

public import BitYPreRoot
public import BitYPreRange

@[expose] public section

/-! Count the preliminary's perfect-power search on the actual
emitted bisection and first-result scan. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost
open BitYArithmetic (powCost)

def powerTree {a : ℕ} (w : SmallFactorPreparation.Power a) : T :=
  .pair (num w.base) (.pair (num w.exponent) (.pair .nil (.pair .nil (.pair .nil (.pair .nil .nil)))))

def powerFound : T :=
  .app (.lam (.mk .arg (.literal .nil)))
    (.mk (index 1) (.mk (index 2) (.mk (.literal .nil) (.mk (.literal .nil)
      (.mk (.literal .nil) (.mk (.literal .nil) (.literal .nil)))))))

noncomputable def powerDecision : T :=
  let b := index 0
  let k := index 1
  let a := index 2
  let two := T.literal (num 2)
  .app (.app (.app dchooseCode
    (.app (.app decisionAnd (.app (.app leCode two) b))
      (.app (.app decisionAnd (.app (.app ltCode b) a))
        (.app (.app decisionAnd (.app (.app leCode two) k))
          (.app (.app YPrograms.code.instDecidableEqNat (.app (.app powCode b) k)) a))))) (.lam powerFound))
      (.lam (.literal .nil))

noncomputable def tryPowerBody : T :=
  .app (.lam powerDecision)
    (.app (.app (.app (.app YPrograms.code.SmallFactorPreparation.rootSearch (index 1)) (index 0))
      (.app sizeCode (index 1))) (.literal (num 0)))

def tryPowerCost (b : ℕ) : ℕ := rootCost b b+rootTestCost b+280*b+750

theorem power_found (b k : ℕ) (cap : T) :
    Call (.pair powerFound (fp (num b) powerDecision (fp (num k) tryPowerBody cap))) .nil
      (.pair (.pair (num b) (.pair (num k) (.pair .nil (.pair .nil (.pair .nil (.pair .nil .nil)))))) .nil) 28 := by
  apply Call.body
  let env := fp .nil powerFound (fp (num b) powerDecision (fp (num k) tryPowerBody cap))
  have bRep : Within (index 1) env (num b) 4 := indexed 1 rfl
  have kRep : Within (index 2) env (num k) 6 := indexed 2 rfl
  have nil : Within (.literal .nil) env .nil 1 := Within.literal
  have fields := Within.mk bRep (Within.mk kRep (Within.mk nil (Within.mk nil (Within.mk nil (Within.mk nil nil)))))
  exact (Within.app Within.lam fields (Within.mk Within.arg Within.literal)).mono (by decide)

theorem try_power_body (a k : ℕ) (ρ : T) (fit : k ≤ a.size) :
    Within tryPowerBody (fp (num k) tryPowerBody (fp (num a) (.lam tryPowerBody) ρ))
      (optionTree ((SmallFactorPreparation.tryPower a k).map powerTree)) (tryPowerCost a.size) := by
  let w := a.size
  let b := SmallFactorPreparation.rootSearch a k w 0
  let cap := fp (num a) (.lam tryPowerBody) ρ
  let env := fp (num k) tryPowerBody cap
  let inner := fp (num b) powerDecision env
  have aRep : Within (index 1) env (num a) 4 := indexed 1 rfl
  have kRep : Within (index 0) env (num k) 2 := indexed 0 rfl
  have size : Within (.app sizeCode (index 1)) env (num w) (38*a.size+10) :=
    (show Within _ _ _ (4+38*a.size+6) from
      BitYArithmetic.size_counted (BitYTrie.frame_counted 1 (num a) (ρ := env) rfl)).mono (by omega)
  have root := root_search_counted (b := w) aRep kRep size (Within.literal (y := num 0)) le_rfl fit le_rfl (by simp)
  have room : b.size ≤ w := Nat.size_le.mpr (by simpa only [Nat.zero_add] using (rootSearch_interval a k w 0).2)
  have expRoom : k.size ≤ w := (size_self _).trans fit
  have bRep : Within (index 0) inner (num b) 2 := indexed 0 rfl
  have kInside : Within (index 1) inner (num k) 4 := indexed 1 rfl
  have aInside : Within (index 2) inner (num a) 6 := indexed 2 rfl
  have powRoom : (b^k).size ≤ w*w+1 := (BitYArithmetic.size_pow b k).trans
    (Nat.add_le_add_right (Nat.mul_le_mul fit room) 1)
  have powPrice : powCost b k ≤ rootTestCost a.size := pow_cap expRoom (max_le (by omega) powRoom)
  have h₀ := le_apply (Within.literal (y := num 2)) bRep
  have h₁ := lt_apply bRep aInside
  have h₂ := le_apply (Within.literal (y := num 2)) kInside
  have h₃ := eq_apply (pow_apply bRep kInside) aInside
  have c₀ := (min_le_right (2:ℕ).size b.size).trans room
  have c₁ := min_le_right b.size a.size
  have c₂ := (min_le_right (2:ℕ).size k.size).trans expRoom
  have c₃ := min_le_right (b^k).size a.size
  have all := decision_and_apply h₀ (decision_and_apply h₁ (decision_and_apply h₂ h₃))
  have boolean : (decide (2≤b) && (decide (b<a) && (decide (2≤k) && decide (b^k=a)))) =
      decide (2≤b ∧ b<a ∧ 2≤k ∧ b^k=a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [boolean] at all
  change Within (.app (.lam powerDecision) _) env _ _
  have result : Within powerDecision inner (optionTree ((SmallFactorPreparation.tryPower a k).map powerTree))
      (rootTestCost w+190*w+480) := by
    unfold SmallFactorPreparation.tryPower
    change Within powerDecision inner (optionTree (Option.map powerTree
      (if h : 2≤b ∧ b<a ∧ 2≤k ∧ b^k=a then some (⟨b,k,h.1,h.2.1,h.2.2.1,h.2.2.2⟩ :
        SmallFactorPreparation.Power a) else none))) _
    split
    · next yes =>
      rw [decide_eq_true yes] at all
      exact (choose_apply all (Within.lam (p := .literal .nil)) Within.lam (b := true) (power_found b k cap)).mono
        (by dsimp only [w]; omega)
    · next no =>
      rw [decide_eq_false no] at all
      have none : Call (.pair (.literal .nil) inner) .nil .nil 1 := Call.body Within.literal
      exact (choose_apply all Within.lam (Within.lam (p := powerFound)) (b := false) none).mono
        (by dsimp only [w]; omega)
  exact (Within.app Within.lam root result).mono (by
    have ws := size_self a.size
    unfold tryPowerCost
    dsimp only [w]
    omega)

theorem first_power_counted {A ρ : T} {a p : ℕ} (arg : Within A ρ (num a) p) :
    Within (.app YPrograms.code.SmallFactorPreparation.power A) ρ
      (optionTree ((SmallFactorPreparation.power a).map powerTree))
      (p + rangeCost a.size + a.size*(tryPowerCost a.size+32)+38*a.size+38) := by
  let code := T.app (.app (.lam (.lam findSomeBody)) (.app YPrograms.code.SmallFactorPreparation.tryPower (index 0)))
    (.app rangeCode (.app sizeCode (index 0)))
  let env := fp (num a) code ρ
  let call := T.pair tryPowerBody (fp (num a) (.lam tryPowerBody) env)
  have setup : Within (.app YPrograms.code.SmallFactorPreparation.tryPower (index 0)) env call 5 := by
    change Within (.app (.lam (.lam tryPowerBody)) (index 0)) env call 5
    exact Within.app Within.lam (indexed 0 (show _ = num a from rfl)) Within.lam
  have size : Within (.app sizeCode (index 0)) env (num a.size) (38*a.size+8) :=
    (show Within _ _ _ (2+38*a.size+6) from
      BitYArithmetic.size_counted (BitYTrie.frame_counted 0 (num a) (ρ := env) rfl)).mono (by omega)
  have tests (k : ℕ) (hk : k ∈ List.range a.size) :
      Call call (num k) (optionTree ((SmallFactorPreparation.tryPower a k).map powerTree)) (tryPowerCost a.size) :=
    Call.body (try_power_body a k env (List.mem_range.mp hk).le)
  have run := findSome_counted (fun k => (SmallFactorPreparation.tryPower a k).map powerTree) (List.range a.size)
    setup (range_counted size) tests
  have map_eq (xs : List ℕ) :
      xs.findSome? (fun k => (SmallFactorPreparation.tryPower a k).map powerTree) =
        (xs.findSome? (SmallFactorPreparation.tryPower a)).map powerTree := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      rw [List.findSome?,List.findSome?]
      cases SmallFactorPreparation.tryPower a k
      · exact ih
      · rfl
  rw [map_eq] at run
  change Within (.app (.lam code) A) ρ _ _
  exact (Within.app Within.lam arg run).mono (by simp only [List.length_range]; omega)

end BitYPre
