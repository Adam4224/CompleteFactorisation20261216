module

public import BitYPrivateGateMounted

@[expose] public section

/-! Packed primes can have exponent one, giving a unary power node
even when the original walk had no unary branch at that prime. -/
noncomputable section
namespace BitYScreen
open BitYCost BitYPrivate BitYPre
open BitXCode (T)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}

open FastEllipticMergedReport (positive join pack)
open BitYArithmetic (powCost powStepCost)

def Cheap {a : ℕ} (t : Tree a) := ∀ {y w : ℕ}, a.size≤w → extractPrice y t≤nodes t*extractUnit w

theorem cheap_cast (h : a=b) (t : Tree a) : Cheap (h ▸ t) ↔ Cheap t := by cases h; rfl
theorem nodes_cast (h : a=b) (t : Tree a) : nodes (h ▸ t) = nodes t := by cases h; rfl

theorem cheap_split {l : Tree a} {r : Tree b} {ha : 2≤a} {hb : 2≤b}
    (hl : Cheap l) (hr : Cheap r) : Cheap (Tree.split ha hb l r) := by
  intro y w wa
  have wa₀ := (Nat.size_le_size (Nat.le_mul_of_pos_right a (show 0<b by omega))).trans wa
  have wb₀ := (Nat.size_le_size (Nat.le_mul_of_pos_left b (show 0<a by omega))).trans wa
  have first := hl (y:=y) wa₀
  have second := hr (y:=y) wb₀
  have leftSize := extract_size y l
  have rightSize := extract_size y r
  have cap := Nat.mul_le_mul (leftSize.2.1.trans wa₀)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (rightSize.2.1.trans wb₀)) 60)
  have list := leftSize.1.trans wa₀
  have localCap : 14*(extract y l).1.length+(extract y l).2.size*(64*(extract y r).2.size+60)+125≤extractUnit w := by
    unfold extractUnit
    omega
  rw [nodes,extractPrice,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem cheap_power {p : SmallPart.Prime a} : Cheap (Tree.power (Tree.prime a p) k) := by
  intro y w wa
  have base := p.1
  let t := Tree.prime a p
  change extractPrice y (Tree.power t k) ≤ nodes (Tree.power t k)*extractUnit w
  have pos : 0<a := by omega
  have wa₀ : a.size≤w := (Nat.size_le_size (by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1≤k+1 by omega))).trans wa
  have cap := extract_size y t
  have first := extract_price_le (y:=y) (t:=t) (by trivial) wa₀
  have e := (Nat.size_le_size (Nat.pow_le_pow_left base (k+1))).trans wa
  rw [Nat.size_pow] at e
  have expWidth : (k+1).size≤w := (size_self _).trans (by omega)
  have kWidth : k.size≤w := (Nat.size_le_size (Nat.le_succ k)).trans expWidth
  have raiseCap := (factor_width_le a.size (k+1).size (fun p hp => cap.2.2 p hp)).trans
    (Nat.mul_le_mul (cap.1.trans wa₀) (Nat.add_le_add_right
      (Nat.mul_le_mul wa₀ (Nat.add_le_add_right (Nat.mul_le_mul_left 64 expWidth) 60)) 46))
  have residual : (extract y t).2≤a := Nat.le_of_dvd pos (FastEllipticMergedReport.residualDvd y t)
  have outWidth := (Nat.size_le_size (Nat.pow_le_pow_left residual (k+1))).trans wa
  have maxWidth : max 1 ((extract y t).2^(k+1)).size≤w+1 := max_le (by omega) (by omega)
  have powCap : powCost (extract y t).2 (k+1)≤w*powStepCost (w+1)+18 := by
    unfold powCost powStepCost
    exact Nat.add_le_add_right (Nat.mul_le_mul expWidth (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul maxWidth (Nat.add_le_add_right (Nat.mul_le_mul_left 64 maxWidth) 60))) 77)) 18
  have localCap : 30*k.size+factorWidth (k+1).size (extract y t).1+powCost (extract y t).2 (k+1)+100≤extractUnit w := by
    unfold extractUnit
    omega
  rw [nodes,extractPrice,Nat.add_mul,Nat.one_mul]
  omega
theorem cheap_join {l : Tree a} {r : Tree b} (hl : Cheap l) (hr : Cheap r) :
    Cheap (join l r) ∧ nodes (join l r) ≤ nodes l+nodes r+1 := by
  unfold join
  split
  · rw [cheap_cast,nodes_cast]
    exact ⟨hr,by omega⟩
  split
  · rw [cheap_cast,nodes_cast]
    exact ⟨hl,by omega⟩
  exact ⟨cheap_split hl hr,by rw [nodes]⟩

theorem cheap_pack {base : ℕ} {fs : Factors} (ok : verified base fs) :
    Cheap (pack base fs ok) ∧ nodes (pack base fs ok) ≤ 3*fs.length+1 := by
  induction fs with
  | nil =>
    rw [pack]
    exact ⟨fun h=>extract_price_le (t:=.one) (by trivial) h,by decide⟩
  | cons p fs ih =>
    obtain ⟨p,e⟩ := p
    cases e with
    | zero => exact False.elim (Nat.not_lt_zero _ (ok (p,0) (List.mem_cons_self ..)).2.2)
    | succ k =>
      have h := ih (fun pe hp => ok pe (List.mem_cons_of_mem _ hp))
      rw [pack]
      have j := cheap_join (cheap_power (k:=k) (p:=(ok (p,k+1) (List.mem_cons_self ..)).1)) h.1
      refine ⟨j.1,j.2.trans ?_⟩
      change 1+1 + nodes (pack base fs _) + 1 ≤ 3*(fs.length+1)+1
      omega
end BitYScreen
#print axioms BitYScreen.cheap_pack
