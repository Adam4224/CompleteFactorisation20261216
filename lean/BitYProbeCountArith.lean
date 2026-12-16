module

public import BitYMetadataNat

@[expose] public section

/-! Counted arithmetic closures for the numerical instruction meters. -/
namespace BitYFeasible
open BitXCode BitYCost
variable {S : Type} {w f g a b : S → ℕ} {e : S → T}
set_option maxHeartbeats 2000000

theorem Num.remainder (x : Num e w f) (y : Num e w g) :
    Num e w (fun s => f s % g s) := by
  refine ⟨x.width.mono (fun _ => Nat.size_le_size (Nat.mod_le _ _)),?_⟩
  obtain ⟨p,_,hp,h⟩ := x.fast
  obtain ⟨q,_,hq,l⟩ := y.fast
  have price : Small w (fun s => BitYArithmetic.divCost (f s) (g s)+31) := by
    unfold BitYArithmetic.divCost
    exact (x.width.mul (((Small.const 159).mul (x.width.mono fun _ => min_le_left _ _)).add
      (.const 192))).add (.const 31)
  refine ⟨.app (.app modCode p) q,_,(hp.add hq).add price,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact Within.mono (BitYArithmetic.mod_counted ha hb) (by omega)

theorem Num.euclid (x : Num e w f) (y : Num e w g) :
    Num e w (fun s => (f s).gcd (g s)) := by
  refine ⟨(x.width.max y.width).mono ?_,?_⟩
  · intro s
    by_cases h : f s = 0
    · simp [h]
    exact (Nat.size_le_size (Nat.le_of_dvd (show 0 < f s by omega)
      (Nat.gcd_dvd_left (f s) (g s)))).trans (le_max_left _ _)
  obtain ⟨p,_,hp,h⟩ := x.fast
  obtain ⟨q,_,hq,l⟩ := y.fast
  have m := x.width.max y.width
  have charge := (m.mul (((Small.const 159).mul m).add (.const 192))).add (.const 48)
  have price := (((x.width.add y.width).add (.const 1)).mul charge).add (.const 20)
  refine ⟨.app (.app gcdCode p) q,_,(hp.add hq).add price,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact Within.mono (BitYArithmetic.gcd_counted ha hb) (by
    unfold BitYArithmetic.gcdCost BitYArithmetic.gcdStepCost; omega)

theorem Num.onEqual (x : Num e w f) (y : Num e w g) (yes : Num e w a) (no : Num e w b) :
    Num e w (fun s => if f s = g s then a s else b s) :=
  (x.branch y (y.branch x yes no) no).eq (by intro s; split_ifs <;> omega)

theorem Num.ifBit {c : S → Bool} (test : Fast e w (fun s => .bit (c s)))
    (yes : Num e w a) (no : Num e w b) :
    Num e w (fun s => if c s then a s else b s) := by
  refine ⟨(yes.width.max no.width).mono (fun _ => by split <;> omega),?_⟩
  obtain ⟨p,_,hp,h⟩ := test
  obtain ⟨q,_,hq,l⟩ := yes.fast
  obtain ⟨r,_,hr,m⟩ := no.fast
  refine ⟨.branch p r q,_,(hp.add (hq.max hr)).add (.const 1),?_⟩
  intro s d
  have v := h s d
  dsimp only at *
  cases hc : c s with
  | false =>
    rw [hc] at v
    exact (Within.no v (m s d)).mono (by omega)
  | true =>
    rw [hc] at v
    exact (Within.yes v (l s d)).mono (by omega)

end BitYFeasible

set_option linter.hashCommand false in
#print axioms BitYFeasible.Num.euclid
