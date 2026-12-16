module

public import BitYScalarArithmetic
public import BitYPreCoeff
public import BitYProbeCountPrime

@[expose] public section

/-! The final proper-factor check returns the canonical divisor and
the original Euclidean instruction debit. -/
namespace BitYScalar
open BitXCode BitYCost BitYFeasible BitYPre
open BitPublicFinalClock (compareRun)
open BitPublicModularClock (unitTicks)
open LiteralPublicFactorJoin (Factor)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

def optionTree {X : Type*} (f : X → T) : Option X → T
  | none => .nil
  | some a => .pair (f a) .nil

theorem option_repr {X : Type*} {R : Rel X} {f : X → T} {o : Option X}
    (h : ∀ a, R a (f a)) : RO R o (optionTree f o) := by
  cases o with
  | none => rfl
  | some a => exact ⟨_,rfl,h a⟩

def compareTree {n : ℕ} [NeZero n] (A : ℕ) (a b : ZMod n) : T :=
  let result := compareRun A a b
  .pair (optionTree (fun t : Factor n => num t.val) result.1) (num result.2)

variable {S : Type} {e : S → T} {w n A : S → ℕ}

theorem sub_val {a b : ∀ s, ZMod (n s)}
    (pos : ∀s, 0<n s) (hn : Num e w n)
    (ha : Fast e w (fun s => residue (n s) (a s))) (hb : Fast e w (fun s => residue (n s) (b s))) :
    Num e w (fun s => (a s-b s).val) := by
  refine ⟨hn.width.mono (fun s => residue_width (pos s) (a s-b s)),?_⟩
  obtain ⟨pn,_,cn,en⟩ := hn.fast
  obtain ⟨pa,_,ca,ea⟩ := ha
  obtain ⟨pb,_,cb,eb⟩ := hb
  have fee := ((Small.const (w:=w) 700).mul ((hn.width.add (.const 1)).pow 2)).add (.const 30)
  refine ⟨.app (.app (.app zmodSubCode pn) pa) pb,_,((cn.add ca).add cb).add fee,?_⟩
  intro s ρ
  simpa only [residue_pos (pos s),residueBasicCost,Nat.add_assoc] using
    mod_sub_counted (pos s) (en s ρ) (ea s ρ) (eb s ρ)

theorem compare_fast {a b : ∀ s, ZMod (n s)} (pos : ∀s, 0<n s) (hA : Num e w A)
    (hn : Num e w n)
    (ha : Fast e w (fun s => residue (n s) (a s))) (hb : Fast e w (fun s => residue (n s) (b s))) :
    Fast e w (fun s =>
      letI : NeZero (n s) := ⟨(pos s).ne'⟩
      compareTree (A s) (a s) (b s)) := by
  let d (s : S) := (a s-b s).val.gcd (n s)
  let c (s : S) := n s / d s
  have x := sub_val pos hn ha hb
  have g : Num e w d := x.gcd hn
  have q : Num e w c := hn.div g
  have m : Num e w (fun s => min (d s) (c s)) :=
    (g.branch q g q).eq (fun _ => by split <;> omega)
  have someFactor := m.fast.pair (Fast.const (w:=w) (e:=e) .nil)
  have zero : Fast e w (fun _ => .nil) := .const _
  have upper := BitYProbeCount.chooseBit (g.le_test (hn.sub (.const 1))) someFactor zero
  have answer := BitYProbeCount.chooseBit ((Num.const 2).le_test g) upper zero
  have charge := (((BitYProbeCount.gcd_fee x hn).add (.const 6)).mul (unit_fee hA hn)).fast
  apply (answer.pair charge).output_eq
  intro s
  letI : NeZero (n s) := ⟨(pos s).ne'⟩
  have dvd : d s ∣ n s := Nat.gcd_dvd_right _ _
  have val := NativePrimeInstructionClock.gcd_value (a s-b s).val (n s)
  change (if decide (2≤d s) then
      (if decide (d s≤n s-1) then T.pair (num (min (d s) (c s))) .nil else .nil) else .nil).pair
      (num (((NativePrimeInstructionClock.gcdMeter (a s-b s).val (n s)).2+6)*unitTicks (A s) (n s)))
    = compareTree (A s) (a s) (b s)
  unfold compareTree compareRun
  dsimp only
  rw [val]
  change _ = (optionTree (fun t : Factor (n s) => num t.val) (PublicCanonicalFactor.check (d s))).pair _
  by_cases lo : 2≤d s
  · by_cases hi : d s≤n s-1
    · have yes : KalaiCompositeHalving.proper (n s) (d s) := ⟨lo,by have := pos s; omega,dvd⟩
      simp only [lo,hi,decide_true,ite_true,PublicCanonicalFactor.check,dite_eq_left yes,optionTree,c]
    · have no : ¬ KalaiCompositeHalving.proper (n s) (d s) := by
        intro h
        exact hi (by have := h.2.1; omega)
      simp [lo,hi,PublicCanonicalFactor.check,no,optionTree]
  · have no : ¬ KalaiCompositeHalving.proper (n s) (d s) := fun h => lo h.1
    simp [lo,PublicCanonicalFactor.check,no,optionTree]

end BitYScalar

#print axioms BitYScalar.compare_fast
