module

public import BitYFeasibleRec
public import BitSeedSelection
public import Batteries.Tactic.OpenPrivate
import all BitSeedSelection

@[expose] public section

/-! Generate the main degree and the time scale uniformly on positive
inputs. A scan through the bit positions suffices. -/
namespace BitYParameters
open BitYFeasible BitXCode
open BitSeedSelection.IntegerSchedule
open private BitSeedSelection.IntegerSchedule.firstTrue_eq from BitSeedSelection
set_option maxHeartbeats 3000000

def check (N j : ℕ) : Prop := 83^3*N.size ≤ 100^3*(2*j+3)^3*N.size.size

theorem exists_check (N : ℕ) (pos : 0 < N) : check N N.size := by
  have full := Nat.size_pos.mpr (Nat.size_pos.mpr pos)
  have mul : N.size ≤ (2*N.size+3)^3 :=
    (by omega : N.size ≤ 2*N.size+3).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  exact (Nat.mul_le_mul (by decide : 83^3 ≤ (100:ℕ)^3) mul).trans
    (Nat.le_mul_of_pos_right _ full)

def search (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let j := search N i
    if 83^3*N.size ≤ 100^3*(2*j+3)^3*N.size.size then j else j+1

theorem search_le (N i : ℕ) : search N i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [search]; split <;> omega

theorem match_degree (N : ℕ) (pos : 0 < N) :
    2*search N N.size+3 = FifthWindowCase.mainDegree N := by
  classical
  have ex : ∃ j, check N j := ⟨_,exists_check N pos⟩
  let t := Nat.find ex
  have hi : t ≤ N.size := Nat.find_min' ex (exists_check N pos)
  have yes (i : ℕ) : check N i ↔ t ≤ i := by
    refine ⟨fun h => Nat.find_min' ex h,fun le => ?_⟩
    have h : check N t := Nat.find_spec ex
    unfold check at *
    exact h.trans (by gcongr)
  have scan (i : ℕ) : search N i = min t i := by
    induction i with
    | zero => simp [search]
    | succ i ih =>
      rw [search,ih]
      split
      next h => have := (yes (min t i)).mp h; omega
      next h => have := mt (yes (min t i)).mpr h; omega
  have test : ∀ i, enoughDegree 83 100 N i = true ↔ t ≤ i := by
    intro i
    rw [enoughDegree,decide_eq_true_eq]
    exact yes i
  rw [← mainDegree_eq pos,mainDegree,degree,BitSeedSelection.IntegerSchedule.firstTrue_eq _ _ _ hi test,scan,min_eq_left hi]

variable {S : Type} {w f : S → ℕ} {e : S → T}

theorem search_fast (a : Num e w f) : Num e w (fun s => search (f s) (f s).size) := by
  refine Num.recursion (x:=fun s => search (f s)) a.size a.width a.width ?_ (.const 0) ?_
  · intro s i le
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((search_le _ _).trans le)
  intro orig _ prev
  have b := a.size.bind (fun u : BitYFeasible.Index (fun s => (f s).size) => u.1) orig
  have d := ((Num.const 2).mul prev).add (.const 3)
  exact Num.branch ((Num.const (83^3)).mul b) (((Num.const (100^3)).mul (d.power 3)).mul b.size)
    prev (prev.add (.const 1))

theorem main_fast (a : Num e w f) (pos : ∀ s, 0 < f s) :
    Num e w (fun s => FifthWindowCase.mainDegree (f s)) :=
  (((Num.const 2).mul (search_fast a)).add (.const 3)).eq fun s => match_degree _ (pos s)

theorem time_fast (a : Num e w f) (pos : ∀ s, 0 < f s) :
    Num e w (fun s => FifthWindowCase.timeBits (f s)) :=
  (main_fast a pos).mul a.size.size

theorem time_small (a : Num e w f) (pos : ∀ s, 0 < f s) :
    Small w (fun s => FifthWindowCase.timeBits (f s)) := by
  have h := (((Small.const 2).mul a.width).add (.const 3)).mul a.width.bits
  apply h.mono
  intro s
  change FifthWindowCase.mainDegree (f s) * (f s).size.size ≤ _
  rw [← match_degree _ (pos s)]
  exact Nat.mul_le_mul_right _ (by have := search_le (f s) (f s).size; omega)

end BitYParameters

#print axioms BitYParameters.time_fast
#print axioms BitYParameters.time_small
