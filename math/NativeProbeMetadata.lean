module

public import NativeProbeCheckedFamily
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The exact initialized metadata is polynomial in input
bit length, from the two integer determinant height bounds. -/
noncomputable section
namespace NativeProbeMetadata

open Finset NativeProbePrintedBudget NativeProbeOrderDiscriminant NativeProbeParameters
open NativeMixedLedger NativeInitializedField
open scoped BigOperators Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000

private theorem pow_succ_two (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    omega

private theorem bits_of_bound {m a : ℕ} (h : m ≤ 2^a) :
    ProbeClassAllowance.bits m ≤ a+1 := by
  by_cases z : m=0
  · subst m
    simp [ProbeClassAllowance.bits]
  have mlt : m<2^(a+1) := h.trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have t := Nat.log_lt_of_lt_pow z mlt
  unfold ProbeClassAllowance.bits
  omega

private theorem ceil_le (G : ℕ) : ceilingSqrt G ≤ G := by
  by_cases z : G=0
  · simp [ceilingSqrt,z]
  rw [ceilingSqrt,if_neg z]
  have h := Nat.sqrt_le_self (G-1)
  omega

private theorem printed_H_bound {b d D G : ℕ} (big : 64≤b) (dd : d≤b)
    (db : D≤2^(b^3)) (gb : G≤2^(b^4)) :
    HInteger d D G ≤ 2^(5*b^5) := by
  let X := ceilingSqrt G
  have bpos : 0<b := by omega
  have b4 : b^4 ≤ b^5 := Nat.pow_le_pow_right bpos (by decide)
  have xb : X≤2^(b^4) := (ceil_le G).trans gb
  have dpart : D^d ≤ 2^(b^4) := by
    calc
      _ ≤ (2^(b^3))^d := Nat.pow_le_pow_left db d
      _ = 2^(b^3*d) := by rw [pow_mul]
      _ ≤ 2^(b^4) := Nat.pow_le_pow_right (by decide)
        (by rw [pow_succ]; exact Nat.mul_le_mul_left _ dd)
  have lb : 1+ProbeClassAllowance.bits X ≤ 2^(b^4+1) := by
    have h := bits_of_bound xb
    exact (show 1+ProbeClassAllowance.bits X ≤ (b^4+1)+1 by omega).trans (pow_succ_two _)
  have tail : (1+ProbeClassAllowance.bits X)^(d-1) ≤ 2^(2*b^5) := by
    calc
      _ ≤ (2^(b^4+1))^(d-1) := Nat.pow_le_pow_left lb _
      _ = 2^((b^4+1)*(d-1)) := by rw [pow_mul]
      _ ≤ 2^(2*b^5) := by
        apply Nat.pow_le_pow_right (by decide)
        have mul := Nat.mul_le_mul_left (b^4+1) (show d-1≤b by omega)
        have product : (b^4+1)*b=b^5+b := by rw [pow_succ]; ring
        rw [product] at mul
        have q : b≤b^5 := by
          simpa only [pow_one] using (Nat.pow_le_pow_right bpos (by decide : 1≤5))
        omega
  have small : d≤b^5 := dd.trans
    (by simpa only [pow_one] using (Nat.pow_le_pow_right bpos (by decide : 1≤5)))
  change 2^d*D^d*X*(1+ProbeClassAllowance.bits X)^(d-1) ≤ _
  calc
    _ ≤ 2^(b^5)*2^(b^5)*2^(b^5)*2^(2*b^5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
        (dpart.trans (Nat.pow_le_pow_right (by decide) b4))) (xb.trans (Nat.pow_le_pow_right (by decide) b4))) tail
    _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; omega

theorem printed_probes_le {b d D G : ℕ} (big : 64≤b) (dd : d≤b)
    (db : D≤2^(b^3)) (gb : G≤2^(b^4)) :
    printedCount b d (HInteger d D G) ≤ b^8 := by
  have bpos : 0<b := by omega
  have Hbound := printed_H_bound big dd db gb
  have h2 : 2*HInteger d D G ≤ 2^(5*b^5+1) := by
    rw [pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_right 2 Hbound
  have bits : ProbeClassAllowance.bits (2*HInteger d D G) ≤ b^6 := by
    have price := bits_of_bound h2
    have five : 7*b^5 ≤ b^6 := by
      calc
        _ = b^5*7 := Nat.mul_comm _ _
        _ ≤ b^5*b := Nat.mul_le_mul_left _ (show 7≤b by omega)
        _ = _ := (pow_succ b 5).symm
    have pp : 0<b^5 := Nat.pow_pos bpos
    omega
  have logroom : Nat.clog 2 (64*(b+1)) ≤ b^2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    have a : 64≤2^b := (by decide : 64≤2^64).trans (Nat.pow_le_pow_right (by decide) big)
    refine (Nat.mul_le_mul a (pow_succ_two b)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [pow_two]; nlinarith only [big])
  have exp_le : b^2≤b^6 := Nat.pow_le_pow_right bpos (by decide)
  have one : 1≤b^6 := Nat.pow_pos bpos
  unfold printedCount
  calc
    _ ≤ (20*b)*(3*b^6) := Nat.mul_le_mul (Nat.mul_le_mul_left _ dd) (by omega)
    _ = 60*b^7 := by rw [pow_succ]; ring
    _ ≤ b^8 := by rw [pow_succ,Nat.mul_comm 60]; exact Nat.mul_le_mul_left _ (by omega)

theorem actual {N k : ℕ} (F : Family N k) (big : 64≤N.size) (ks : k≤N.size)
    (degree : ∀ j, F.level j+2≤N.size)
    (bad : ∀ j, F.bad j = NativeProbeParameters.bad (F.proposal j))
    (Dsize : ∀ j, D (F.proposal j)≤2^(N.size^3))
    (Gsize : ∀ j, G (F.proposal j)≤2^(N.size^4))
    (count : ∀ j, F.probeCount j=printedCount N.size (F.level j+2) (H (F.proposal j))) :
    PhysicalColumnAllowance.metadata F ≤ N.size^10 := by
  let b := N.size
  have bp : 0<b := by omega
  have b3 : b^3≤b^8 := Nat.pow_le_pow_right bp (by decide)
  have b1 : b≤b^8 := by simpa only [pow_one] using (Nat.pow_le_pow_right bp (by decide : 1≤8))
  have each (j : FieldSlot k) :
      (F.proposal j).f.natDegree+2+F.probeCount j+(F.bad j).natAbs.size ≤ 4*b^8 := by
    have dj := degree j
    have cj : F.probeCount j ≤ b^8 := by
      rw [count j]
      have h : H (F.proposal j) = HInteger (F.level j+2) (D (F.proposal j)) (G (F.proposal j)) := by
        unfold H HInteger
        rw [exact_ceiling (F.proposal j),show F.level j+2-1=F.level j+1 by omega]
      rw [h]
      exact printed_probes_le big dj (Dsize j) (Gsize j)
    have sb : (F.bad j).natAbs.size ≤ b^3+1 := by
      rw [bad j]
      exact (Nat.size_le_size (Dsize j)).trans_eq Nat.size_pow
    rw [(F.proposal j).degree]
    omega
  unfold PhysicalColumnAllowance.metadata
  have sum := Finset.sum_le_sum (s:=univ) (fun j (_ : j∈(univ:Finset (FieldSlot k))) => each j)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_option,Fintype.card_fin] at sum
  have fit : (k+1)*(4*b^8) ≤ 8*b^9 := by
    calc
      _ ≤ (2*b)*(4*b^8) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [pow_succ]; ring
  have tail : 9*b^9≤b^10 := by rw [pow_succ,Nat.mul_comm 9]; exact Nat.mul_le_mul_left _ (by omega)
  have b9 : 5≤b^9 := (show 5≤b by omega).trans
    (by simpa only [pow_one] using (Nat.pow_le_pow_right bp (by decide : 1≤9)))
  have sum' : (∑ j : FieldSlot k, ((F.proposal j).f.natDegree+2+F.probeCount j+(F.bad j).natAbs.size)) ≤
      (k+1)*(4*b^8) := by simpa only [Nat.cast_id,Nat.succ_eq_add_one] using sum
  change _ ≤ b^10
  calc
    _ ≤ 5+8*b^9 := Nat.add_le_add_left (sum'.trans fit) 5
    _ ≤ 9*b^9 := by omega
    _ ≤ _ := tail

end NativeProbeMetadata
