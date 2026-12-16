module

public import BitYSetupRate
public import BitYSetupFieldAdapter

@[expose] public section

/-! Recover the precise row bound wanted by the charged setup from
the strengthened pool result. One constant suffices for either degree. -/
namespace BitYSetup
open BitXCode BitYCost BitYProbeCount
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

abbrev Assembled (n m : ℕ) := RP (Field.Strong n) (RL (Field.Strong m))

theorem access_bound {n b : ℕ} (le : n ≤ b) :
    access (n+3)+20 ≤ 250*(b+1)^2 := by
  have m := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n+3))
  unfold access
  calc
    _ ≤ (b+3)*(15*(b+3)+30)+20 := by gcongr <;> omega
    _ ≤ _ := by nlinarith

theorem erase_list {α : Type} {R S : Rel α} {xs : List α} {v : T} (h : RL R xs v)
    (map : ∀ a t, R a t → S a t) : RL S xs v := by
  induction xs generalizing v with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨x,t,rfl,u,w⟩ := h
    exact ⟨x,t,rfl,map a x u,ih w⟩

theorem priced_row {n b : ℕ} (le : n ≤ b) (a : Accepted n) (t : T)
    (h : Field.Strong n a t) : PricedRow n (250*(b+1)^2) a t :=
  fun j => (h.2 j).mono (access_bound le)

theorem assembled {n m b : ℕ} {p : Records n m} {t : T} (hn : n ≤ b) (hm : m ≤ b)
    (h : Assembled n m p t) : Rows n m p t ∧ PricedRows n m (250*(b+1)^2) p t := by
  obtain ⟨x,u,rfl,a,l⟩ := h
  exact ⟨⟨x,u,rfl,a.1,erase_list l (fun _ _ s => s.1)⟩,
    ⟨x,u,rfl,priced_row hn _ _ a,erase_list l (priced_row hm)⟩⟩

end BitYSetup
set_option linter.hashCommand false in
#print axioms BitYSetup.assembled
