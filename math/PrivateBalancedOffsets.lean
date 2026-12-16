module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The multiplicity of balanced octave offsets in Section 3. -/
noncomputable section
namespace PrivateBalancedOffsets
open Finset
open scoped Classical BigOperators
abbrev Off (w : ℕ) := ↥(Icc (-(w:ℤ)) (w:ℤ))
def Words (w : ℕ) : ℕ → Type
  | 0 => PUnit
  | k+1 => Off w × Words w k
instance wordsFinite (w : ℕ) : (k : ℕ) → Fintype (Words w k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => @instFintypeProd _ _ (inferInstanceAs (Fintype (Off w))) (wordsFinite w k)

def total (w : ℕ) : (k : ℕ) → Words w k → ℤ
  | 0, _ => 0
  | k+1, u => u.1.val + total w k u.2

def mass (w k : ℕ) (s : ℤ) := Fintype.card {x : Words w k // total w k x = s}
def interval (w : ℕ) (s : ℤ) := Icc (s-w) (s+w)

private def lastStep (w k : ℕ) (s : ℤ) :
    {x : Words w (k+1) // total w (k+1) x = s} ≃
      Σ t : ↥(interval w s), {y : Words w k // total w k y = t.val} where
  toFun x := by
    let u : Off w × Words w k := x.val
    have he : u.1.val + total w k u.2 = s := x.property
    have hb := mem_Icc.mp u.1.property
    exact ⟨⟨total w k u.2,mem_Icc.mpr ⟨by omega, by omega⟩⟩,u.2,rfl⟩
  invFun y := by
    have hb := mem_Icc.mp y.1.property
    exact ⟨(⟨s-y.1.val,mem_Icc.mpr ⟨by omega,by omega⟩⟩,y.2.val),
      show s-y.1.val + total w k y.2.val=s by rw [y.2.property]; omega⟩
  left_inv x := by
    obtain ⟨⟨a,y⟩,h⟩ := x
    change a.val + total w k y = s at h
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (show s-total w k y=a.val by omega)) rfl
  right_inv y := by
    obtain ⟨⟨t,ht⟩,⟨a,ha⟩⟩ := y
    change total w k a=t at ha
    subst t
    rfl

theorem recur (w k : ℕ) (s : ℤ) :
    mass w (k+1) s = ∑ t ∈ interval w s, mass w k t := by
  unfold mass
  rw [Fintype.card_congr (lastStep w k s),Fintype.card_sigma]
  exact Finset.sum_coe_sort (interval w s) (mass w k)

private theorem reflection (w k : ℕ) : ∀ s : ℤ, mass w k (-s)=mass w k s := by
  induction k with
  | zero =>
    intro s
    unfold mass
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => by change (0:ℤ)= -s ↔ 0=s; omega)
  | succ k ih =>
    intro s
    rw [recur,recur]
    refine Finset.sum_equiv (Equiv.neg ℤ) ?_ ?_
    · intro i
      change i∈Icc (-s-w) (-s+w) ↔ -i∈Icc (s-w) (s+w)
      simp only [mem_Icc]
      omega
    · exact fun i _ => (ih i).symm

private theorem slide (w k : ℕ) (s : ℤ) :
    mass w (k+1) s + mass w k (s+w+1) =
       mass w (k+1) (s+1) + mass w k (s-w) := by
  rw [recur,recur]
  let both := Icc (s-w) (s+w+1)
  have left : insert (s+w+1) (interval w s)=both := by
    ext i; simp only [interval,both,mem_insert,mem_Icc]; omega
  have right : insert (s-w) (interval w (s+1))=both := by
    ext i; simp only [interval,both,mem_insert,mem_Icc]; omega
  have lno : s+w+1 ∉ interval w s := by simp [interval]
  have rno : s-w ∉ interval w (s+1) := by simp only [interval,mem_Icc]; omega
  have eq := congrArg (fun t : Finset ℤ => ∑ u ∈ t, mass w k u) (left.trans right.symm)
  rw [sum_insert lno,sum_insert rno] at eq
  omega

theorem decreasing (w k : ℕ) : Antitone (fun n : ℕ => mass w k n) := by
  induction k with
  | zero =>
    apply antitone_nat_of_succ_le
    intro n
    have empty : IsEmpty {x : Words w 0 // total w 0 x = ((n+1:ℕ):ℤ)} :=
      ⟨fun x => by have h := x.property; change (0:ℤ)=((n+1:ℕ):ℤ) at h; omega⟩
    rw [mass,Fintype.card_eq_zero]
    exact Nat.zero_le _
  | succ k ih =>
    apply antitone_nat_of_succ_le
    intro n
    have h := slide w k n
    have le : (Int.natAbs ((n:ℤ)-w)) ≤ n+w+1 := by omega
    have low := ih le
    change mass w k ((n+w+1:ℕ):ℤ) ≤ mass w k (((n:ℤ)-w).natAbs:ℤ) at low
    have absMass (a : ℤ) : mass w k (a.natAbs:ℤ)=mass w k a := by
      cases a with
      | ofNat _ => rfl
      | negSucc m => exact (reflection w k (Int.ofNat (m+1))).symm
    rw [absMass] at low
    push_cast at low ⊢
    omega

theorem central (w k : ℕ) (s : ℤ) : mass w k s ≤ mass w k 0 := by
  have h := decreasing w k (Nat.zero_le s.natAbs)
  change mass w k (s.natAbs:ℤ) ≤ mass w k 0 at h
  cases s with
  | ofNat n => exact h
  | negSucc n =>
    exact (reflection w k (Int.ofNat (n+1))).le.trans h

theorem offSize (w : ℕ) : Fintype.card (Off w)=2*w+1 := by
  rw [Fintype.card_coe,Int.card_Icc]
  rw [show (w:ℤ)+1- -(w:ℤ)=((2*w+1:ℕ):ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

theorem wordsSize (w k : ℕ) : Fintype.card (Words w k)=(2*w+1)^k := by
  induction k with
  | zero => change Fintype.card PUnit = _; simp
  | succ k ih =>
    change Fintype.card (Off w × Words w k) = _
    rw [Fintype.card_prod,offSize,ih,pow_succ']

private theorem support (w : ℕ) : ∀ k (v : Words w k),
    -((k:ℤ)*w) ≤ total w k v ∧ total w k v ≤ (k:ℤ)*w := by
  intro k
  induction k with
  | zero => intro _; norm_num [total]
  | succ k ih =>
    intro v
    have h := ih v.2
    have o := mem_Icc.mp v.1.property
    change -(((k+1:ℕ):ℤ)*w)≤v.1.val+total w k v.2 ∧
      v.1.val+total w k v.2≤((k+1:ℕ):ℤ)*w
    push_cast; constructor <;> nlinarith only [h.1,h.2,o.1,o.2]

theorem printedLower (w k : ℕ) :
    (2*w+1)^k ≤ (2*k*w+1)*mass w k 0 := by
  let R := Icc (-((k:ℤ)*w)) ((k:ℤ)*w)
  let eqv : Words w k ≃ Σ z : ↥R, {v : Words w k // total w k v = z.val} := {
    toFun := fun v => ⟨⟨total w k v,mem_Icc.mpr (support w k v)⟩,v,rfl⟩
    invFun := fun y => y.2.val
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨z,hz⟩,⟨v,hv⟩⟩
      change total w k v=z at hv
      subst z
      rfl }
  have card := Fintype.card_congr eqv
  rw [wordsSize,Fintype.card_sigma] at card
  change (2*w+1)^k = ∑ z : ↥R, mass w k z.val at card
  have bound := sum_le_sum (s:=(univ:Finset ↥R)) (fun z _ => central w k z.val)
  have rcard : Fintype.card (↥R)=2*k*w+1 := by
    rw [Fintype.card_coe,Int.card_Icc]
    rw [show (k:ℤ)*w+1- -((k:ℤ)*w)=((2*k*w+1:ℕ):ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [sum_const,card_univ,nsmul_eq_mul,rcard] at bound
  exact card.le.trans bound

end PrivateBalancedOffsets
#print axioms PrivateBalancedOffsets.printedLower
