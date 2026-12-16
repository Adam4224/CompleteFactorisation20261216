module

public import BitYProbeCountMeters

@[expose] public section

/-! Running the actual metered Euler–Jacobi scan. The bound uses the
numeric constant and the bit length of the candidate, with no power
of the candidate itself. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible NativePrimeInstructionClock NativeEulerJacobi
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {S : Type} {w a n C k : S → ℕ} {e : S → T}

theorem chooseBit {g : S → Bool} {x y : S → T} (h : Fast e w (fun s => .bit (g s)))
    (yes : Fast e w x) (no : Fast e w y) :
    Fast e w (fun s => if g s then x s else y s) := by
  obtain ⟨p,_,hp,ep⟩ := h
  obtain ⟨q,_,hq,eq⟩ := yes
  obtain ⟨r,_,hr,er⟩ := no
  refine ⟨.branch p r q,_,(hp.add (hq.max hr)).add (.const 1),?_⟩
  intro s d
  have v := ep s d
  dsimp only at *
  cases hc : g s with
  | false =>
    rw [hc] at v
    exact (Within.no v (er s d)).mono (by omega)
  | true =>
    rw [hc] at v
    exact (Within.yes v (eq s d)).mono (by omega)

theorem base_fee (x : Num e w a) (y : Num e w n) (pos : ∀ s, 0 < n s) :
    Num e w (fun s => (meteredBase (n s) (a s)).2) := by
  have gcd := (Num.const 8).mul (gcd_fee x y)
  have jac := (Num.const 32).mul (jac_fee x y pos)
  have pow := (Num.const 4).mul (power_fee (y.div (.const 2)))
  have overhead := (Num.const 16).mul (y.size.add (.const 1))
  have yes := ((gcd.add jac).add pow).add overhead
  exact ((x.euclid y).onEqual (.const 1) yes (gcd.add overhead)).eq (by
    intro s
    simp only [meteredBase,gcd_value,power_eq]
    split <;> rfl)

theorem base_price (n : ℕ) : BitYArithmetic.basePrice n ≤
    1000000*(1+Nat.size 1+1)*(n+1)^8 := by
  apply le_trans _ (BitYArithmetic.testPrice_bound 1 n)
  have pos : 0 < 1*(n+1)^5 := by positivity
  have := Nat.le_mul_of_pos_left (BitYArithmetic.scanPrice n) pos
  unfold BitYArithmetic.testPrice
  unfold BitYArithmetic.scanPrice at *
  omega

theorem base_bit (x : Num e w a) (y : Num e w n)
    (lt : ∀ s, a s < n s) (big : ∀ s, 1 < n s) (odd : ∀ s, (n s)%2=1) :
    Fast e w (fun s => .bit (meteredBase (n s) (a s)).1) := by
  obtain ⟨p,_,hp,ep⟩ := x.fast.pair y.fast
  have b := ((Small.const (1000000*(1+Nat.size 1+1))).mul
    ((y.width.add (.const 1)).pow 8)).mono
    (g:=fun s => BitYArithmetic.basePrice (n s).size) (fun _ => base_price _)
  refine ⟨.app (.lam BitYArithmetic.baseCode) p,_,(hp.add b).add (.const 2),?_⟩
  intro s c
  dsimp only
  rw [base_value _ _ (big s) (Nat.odd_iff.mpr (odd s))]
  exact (Within.app .lam (ep s c) (BitYArithmetic.base_counted _ _ _ (lt s) (odd s) (big s))).mono
    (by omega)

def scanPair (n i : ℕ) := T.pair (.bit (meteredScan n i).1) (num (meteredScan n i).2)

theorem scan_exec (y : Num e w n) (len : Num e w k) (lim : Small w k)
    (ok : ∀ s, k s = 0 ∨ k s < n s ∧ 1 < n s ∧ n s%2=1) :
    Fast e w (fun s => scanPair (n s) (k s)) := by
  let x := fun s i => scanPair (n s) i
  refine Fast.iterate (x:=x) len lim (.const (.pair (.bit true) (num 0))) ?_
  let r := fun u : Index k => u.1
  have h (u : Index k) : k u.1 < n u.1 ∧ 1 < n u.1 ∧ n u.1%2=1 :=
    (ok u.1).resolve_left (by have := u.2.isLt; omega)
  have prev := state e w k x
  unfold x scanPair at prev
  have index := (BitYFeasible.index e x lim).add (.const 1)
  have n' := y.bind r (base e w k x)
  have old : Num (inputs e k x) (fun u => w u.1)
      (fun u => (meteredScan (n u.1) u.2.val).2) := by
    apply Num.of_small _ prev.right
    apply ((lim.mul ((Small.const 128).mul (y.width.add (.const 1)))).pull r).mono
    intro u
    exact (scan_bound (by have := h u; omega) (by have := h u; omega)).trans
      (Nat.mul_le_mul_right _ u.2.isLt.le)
  have flag := base_bit index n' (fun u => lt_of_le_of_lt u.2.isLt (h u).1)
    (fun u => (h u).2.1) (fun u => (h u).2.2)
  have fee := base_fee index n' (fun u => (h u).2.1.le)
  have work := chooseBit flag (prev.left.pair (fee.add old).fast)
    ((Fast.const (.bit false)).pair fee.fast)
  convert work using 1
  funext u
  dsimp only [x,scanPair,r]
  rw [meteredScan]
  dsimp only
  split <;> rfl


theorem eqBit (x : Num e w a) (y : Num e w n) :
    Fast e w (fun s => .bit (decide (a s = n s))) := by
  obtain ⟨p,_,hp,ep⟩ := x.fast
  obtain ⟨q,_,hq,eq⟩ := y.fast
  have fee := ((Small.const 76).mul x.width).add (.const 100)
  refine ⟨.app (.app eqCode p) q,_,(hp.add hq).add fee,?_⟩
  intro s c
  obtain ⟨_,hx,ex⟩ := ep s c
  obtain ⟨_,hy,ey⟩ := eq s c
  exact Within.mono (BitYArithmetic.eq_counted ex ey) (by omega)

def skip (n : ℕ) := if n ≤ 1 then 1 else if n%2=0 then 1 else 0

def length (C n : ℕ) := if skip n = 1 then 0 else bound C n

theorem len_ok (C n : ℕ) :
    length C n = 0 ∨ length C n < n ∧ 1 < n ∧ n%2=1 := by
  unfold length skip
  by_cases h : n ≤ 1
  · simp [h]
  by_cases even : n%2=0
  · simp [h,even]
  simp only [h,even,ite_false,show (0:ℕ) ≠ 1 by decide]
  exact Or.inr ⟨bound_lt C (by omega),by omega,by omega⟩

def encodeTest (C n : ℕ) := T.pair (.bit (meteredTest C n).1) (num (meteredTest C n).2)

theorem test_eq (C n : ℕ) :
    encodeTest C n =
      if decide (skip n=1) then .pair (.bit (decide (n=2))) (num (16*(n.size+1)))
      else .pair (.bit (meteredScan n (length C n)).1)
        (num ((meteredScan n (length C n)).2+16*(n.size+1))) := by
  have hs : skip n = 1 ↔ n < 2 ∨ Even n := by
    rw [Nat.even_iff]
    by_cases small : n ≤ 1
    · simp [skip,small,show n < 2 by omega]
    simp [skip,small,show ¬ n < 2 by omega]
  by_cases h : n=2
  · subst n
    rfl
  simp only [encodeTest,meteredTest,h,ite_false,decide_false,length,decide_eq_true_eq,hs]
  split <;> rfl

theorem metered (x : Num e w C) (small : Small w C) (y : Num e w n) :
    Fast e w (fun s => encodeTest (C s) (n s)) := by
  have cap := x.mul ((y.size.add (.const 1)).power 5)
  have diff := y.sub (.const 1)
  have b : Num e w (fun s => bound (C s) (n s)) :=
    (diff.branch cap diff cap).eq (by intro s; unfold bound; split <;> omega)
  have bypass : Num e w (fun s => skip (n s)) :=
    y.branch (.const 1) (.const 1)
      ((y.remainder (.const 2)).onEqual (.const 0) (.const 1) (.const 0))
  have len : Num e w (fun s => length (C s) (n s)) :=
    bypass.onEqual (.const 1) (.const 0) b
  have lim : Small w (fun s => length (C s) (n s)) := by
    apply (small.mul ((y.width.add (.const 1)).pow 5)).mono
    intro s
    unfold length bound
    split <;> omega
  have bits := scan_exec y len lim (fun s => len_ok _ _)
  unfold scanPair at bits
  have scan : Num e w (fun s => (meteredScan (n s) (length (C s) (n s))).2) := by
    apply Num.of_small _ bits.right
    apply (lim.mul ((Small.const 128).mul (y.width.add (.const 1)))).mono
    intro s
    rcases len_ok (C s) (n s) with z | ok
    · simp [z,meteredScan]
    exact scan_bound (by omega) ok.1.le
  have fee := (Num.const 16).mul (y.size.add (.const 1))
  simp only [test_eq]
  exact chooseBit (eqBit bypass (.const 1)) ((eqBit y (.const 2)).pair fee.fast)
    (bits.left.pair (scan.add fee).fast)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.metered
