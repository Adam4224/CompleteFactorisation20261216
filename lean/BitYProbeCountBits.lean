module

public import BitYProbeCountRead

@[expose] public section

/-! Binary slices of the prepared buffer. The offsets below are computed
on the evaluator, with a charge for each individual selected bit. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible BitYMetadata NativeProbeFairBits
variable {S : Type} {e : S → T} {w d k : S → ℕ} {f : ∀ s, Bits (k s)}

theorem toNat {g : S → Bool} (h : Fast e w (fun s => .bit (g s))) :
    Num e w (fun s => (g s).toNat) := by
  apply Num.of_small ((Small.const 1).mono (by intro s; cases g s <;> decide))
  obtain ⟨p,_,hp,ep⟩ := h
  refine ⟨.branch p (.literal (num 0)) (.literal (num 1)),_,hp.add (.const 2),?_⟩
  intro s c
  have v := ep s c
  dsimp only at *
  cases h : g s with
  | false => rw [h] at v; exact Within.no v .literal
  | true => rw [h] at v; exact Within.yes v .literal

theorem getBit (h : Fast e w (fun s => .bits (List.ofFn (f s)))) (lim : Small w k)
    (i : ∀ s, Fin (k s)) (idx : Num e w (fun s => (i s).val)) :
    Num e w (fun s => (f s (i s)).toNat) := by
  obtain ⟨p,_,hp,ep⟩ := h
  obtain ⟨q,_,hq,eq⟩ := idx.fast
  have fee := (lim.mul (((Small.const 15).mul lim.bits).add (.const 50))).add (.const 13)
  apply toNat
  refine ⟨.app (.lam atBit) (.mk p q),_,((hp.add hq).add fee).add (.const 3),?_⟩
  intro s c
  exact (Within.app .lam ((ep s c).mk (eq s c)) (bit_count _ _ _ _)).mono
    (by unfold readFee; omega)

theorem decode_sum (k : ℕ) (u : Bits k) :
    (decode k u).val = ∑ i : Fin k, (u i).toNat * 2^i.val := by
  induction k with
  | zero => simp [decode,noBits]
  | succ k ih =>
    rw [decode_succ,Fin.sum_univ_succ,ih,Finset.mul_sum]
    congr 1
    · cases h : u 0 <;> simp [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ,pow_succ]
    ring

theorem select (h : Fast e w (fun s => .bits (List.ofFn (f s)))) (lim : Small w k)
    (len : Num e w d) (sd : Small w d)
    (atIdx : ∀ s, Fin (d s) → Fin (k s))
    (addr : Num (elemInput e d) (fun u => w u.1)
      (fun u => (atIdx u.1 u.2).val)) :
    Num e w (fun s => (decode (d s) (fun i => f s (atIdx s i))).val) := by
  let r := fun u : Index d => u.1
  have b := elemBase e d w
  have i := elemI e sd
  have bit := getBit (f:=fun u => f (r u)) (Fast.bind r b h) (lim.pull r)
    (fun u => atIdx u.1 u.2) addr
  have p := (Num.const 2).pow i ((sd.pull r).mono (fun u => u.2.isLt.le))
  have vec := Vec.ofFn
    (F:=fun s i => (((f s (atIdx s i)).toNat * 2^i.val : ℕ) : ℤ))
    len sd (BitYMetadata.cast (bit.mul p))
  apply vec.sum.abs.eq
  intro s
  simp only [List.sum_ofFn,← Nat.cast_sum,Int.natAbs_natCast,decode_sum]

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.select
