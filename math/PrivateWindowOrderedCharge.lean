module

public import PrivateWindowEntropy

@[expose] public section

noncomputable section
namespace PrivateWindowOrderedCharge
open Finset PrivateWindowEntropy PrivateBalancedOffsets
open scoped Classical BigOperators
set_option maxHeartbeats 1400000

abbrev Band (c w : ℕ) := ↥(Icc (c-w) (c+w))
def asBand {c w : ℕ} (cw : w≤c) (x : Off w) : Band c w := by
  have z := mem_Icc.mp x.property
  have order : (w:ℤ)≤(c:ℤ) := by exact_mod_cast cw
  have pos : 0≤(c:ℤ)+x.val := by linarith only [order,z.1]
  have hl : ((c-w:ℕ):ℤ) ≤ (((c:ℤ)+x.val).toNat:ℤ) := by
    rw [Int.ofNat_sub cw, Int.toNat_of_nonneg pos]; linarith only [z.1]
  have hr : ((((c:ℤ)+x.val).toNat):ℤ)≤((c+w:ℕ):ℤ) := by
    rw [Int.toNat_of_nonneg pos, Nat.cast_add]; linarith only [z.2]
  exact ⟨((c:ℤ)+x.val).toNat,mem_Icc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩⟩

theorem asBand_val {c w : ℕ} (cw : w≤c) (x : Off w) :
    ((asBand cw x).val:ℤ)=(c:ℤ)+x.val := by
  have z := mem_Icc.mp x.property
  exact Int.toNat_of_nonneg (by omega)

private def slots (w : ℕ) : (k : ℕ)→Words w k→Fin k→Off w
  | 0,_,t => Fin.elim0 t
  | k+1,x,t => (Fin.cons (α:=fun _ => Off w) x.1 (slots w k x.2)) t

private theorem slotInj (w : ℕ) : ∀ k, Function.Injective (slots w k) := by
  intro k
  induction k with
  | zero => intro x y _; exact @Subsingleton.elim PUnit _ x y
  | succ k ih =>
    intro x y h
    change (x : Off w × Words w k)=y
    apply Prod.ext
    · simpa only [slots,Fin.cons_zero] using congrFun h 0
    · apply ih
      funext t
      simpa only [slots,Fin.cons_succ] using congrFun h t.succ

private theorem slotSum (w : ℕ) : ∀ k (x : Words w k),
    (∑ t,(slots w k x t).val)=total w k x := by
  intro k
  induction k with
  | zero => intro x; simp [total]
  | succ k ih =>
    intro x
    rw [Fin.sum_univ_succ]
    simp only [slots,Fin.cons_succ,Fin.cons_zero,ih,total]

theorem balancedWords {c w : ℕ} (cw : w≤c) (k : ℕ) :
    mass w k 0 ≤ Fintype.card (BalancedWords (fun t : Band c w => t.val) k (k*c)) := by
  let map (x : {a : Words w k // total w k a=0}) :
      BalancedWords (fun t : Band c w => t.val) k (k*c) := ⟨
    fun i => asBand cw (slots w k x.val i),by
      have foo : (∑ t,((asBand cw (slots w k x.val t)).val:ℤ))=(k:ℤ)*c := by
        simp only [asBand_val,sum_add_distrib,slotSum,x.property,add_zero,sum_const,
          card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact_mod_cast foo⟩
  apply Fintype.card_le_of_injective map
  intro x y eq
  apply Subtype.ext
  apply slotInj w k
  funext i
  apply Subtype.ext
  have z := congrArg (fun a : BalancedWords (fun t : Band c w => t.val) k (k*c) =>
    ((a.val i).val:ℤ)) eq
  change ((asBand cw (slots w k x.val i)).val:ℤ)=((asBand cw (slots w k y.val i)).val:ℤ) at z
  simpa only [asBand_val,add_right_inj] using z

theorem originalWindow {c w : ℕ} (cw : w≤c) (k C : ℕ) (b : Band c w→ℕ)
    (room : ∀ i,k≤b i) (price : ∀ i,2^i.val ≤ C*(b i+1-k)) :
    (2*w+1)^k*2^(k*c) ≤ (2*k*w+1)*(k.factorial*C^k)*
      PrivateWindowEntropy.count (fun t : Band c w => t.val) b k (k*c) := by
  have bal := printedLower w k
  have words := balancedWords cw k
  have charged := wordBound (fun t : Band c w => t.val) b k (k*c) C room price
  calc
    _ ≤ ((2*k*w+1)*mass w k 0)*2^(k*c) := Nat.mul_le_mul_right _ bal
    _ ≤ ((2*k*w+1)*Fintype.card (BalancedWords (fun t : Band c w => t.val) k (k*c)))*2^(k*c) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ words)
    _ = _ := Nat.mul_assoc _ _ _
    _ ≤ (2*k*w+1)*((k.factorial*C^k)*PrivateWindowEntropy.count (fun t : Band c w => t.val) b k (k*c)) :=
      Nat.mul_le_mul_left _ charged
    _ = _ := (Nat.mul_assoc _ _ _).symm
end PrivateWindowOrderedCharge
#print axioms PrivateWindowOrderedCharge.originalWindow
