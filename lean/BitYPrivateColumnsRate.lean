module

public import BitYPrivateColumnsCost
public import BitYPrivateInitRate

@[expose] public section

/-! The column count may be large, while its binary width and the
cost of adding the installed entries both have rate zero. -/
noncomputable section
namespace BitYPrivate

open Filter BitYBackend
open BitYPre (size_self)
open BitYArithmetic (size_add size_mul)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open BitSeedSelection.IntegerSchedule (mainTime)

set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def columnBase (k N : ℕ) : ℕ := 2^BitPrivateNumberSchedule.baseBits k N

theorem column_base_size_le (k N : ℕ) : (columnBase k N).size≤2*mainTime N+1 := by
  unfold columnBase
  rw [Nat.size_pow]
  exact Nat.add_le_add_right (BitYSeed.beta_bound k N) 1

theorem column_base_width_rate {X : ℕ → Type} (k : ℕ) : Rate (X := X) 0 (fun N _ => (columnBase k N).size) :=
  (((Rate.c 2).left main_time_rate).add (Rate.c 1)).mono (Eventually.of_forall fun N _ => column_base_size_le k N)

def columnWordWidth (n m B M : ℕ) : ℕ := n.size+m.size+B.size+M+10

theorem column_fixed_size (n B : ℕ) : (columnFixed n B).size≤n.size+B.size+6 := by
  have n₂ := size_add n 2
  have t := size_mul (n+2) B
  have sum := size_add ((n+2)*B) 2
  have b : (2:ℕ).size=2 := rfl
  rw [b] at n₂ sum
  unfold columnFixed
  omega

private theorem column_padding_size (B : ℕ) : (1+2*B+2).size≤B.size+7 := by
  have a := size_mul 2 B
  have b := size_add 1 (2*B)
  have c := size_add (1+2*B) 2
  have one : (1:ℕ).size=1 := rfl
  have two : (2:ℕ).size=2 := rfl
  rw [two] at a c
  rw [one] at b
  omega

private theorem column_entry_sizes (N n m B M : ℕ) (a : FieldSlot N.size → ProbeNumbers)
    (hm : ∀ i,(a i).bad.natAbs.size≤M ∧ (a i).count.size≤M) :
    let W := columnWordWidth n m B M
    (∀ i, columnPartPrice (columnFixed n B) (a i)≤300*(W+1) ∧ (columnValue (columnFixed n B) (a i)).size≤W+2) ∧
    (∀ i, columnPartPrice (columnFixed m B) (a i)≤300*(W+1) ∧ (columnValue (columnFixed m B) (a i)).size≤W+2) := by
  dsimp only
  have lo : M≤columnWordWidth n m B M := by unfold columnWordWidth; omega
  have left : (columnFixed n B).size≤columnWordWidth n m B M :=
    (column_fixed_size n B).trans (by unfold columnWordWidth; omega)
  have right : (columnFixed m B).size≤columnWordWidth n m B M :=
    (column_fixed_size m B).trans (by unfold columnWordWidth; omega)
  exact ⟨fun i => column_entry_width left ((hm i).1.trans lo) ((hm i).2.trans lo),
    fun i => column_entry_width right ((hm i).1.trans lo) ((hm i).2.trans lo)⟩

theorem columns_value_size_le (k N n m M : ℕ) (a : FieldSlot N.size→ProbeNumbers)
    (fields : ∀ i,(a i).bad.natAbs.size≤M ∧ (a i).count.size≤M) :
    (BitPrivateInitializedSlot.columns k N n m a).size ≤
      N.size.size+columnWordWidth n m (columnBase k N) M+10 := by
  let B := columnBase k N
  let W := columnWordWidth n m B M
  let p := columnValue (columnFixed n B) (a none)
  let q := columnPrefix (columnFixed m B) a N.size
  obtain ⟨left,right⟩ := column_entry_sizes N n m B M a fields
  have a₁ : p.size≤W+2 := (left none).2
  have a₂ : q.size≤N.size.size+W+3 := column_prefix_width a (fun i => (right i).2) N.size
  have b := size_add p q
  have c := size_add (1+2*B+2) (p+q)
  have d := column_padding_size B
  have e : B.size≤W := by unfold W columnWordWidth; omega
  rw [columns_source]
  change (1+2*B+2+(p+q)).size≤N.size.size+W+10
  omega

def columnsBodyFee (k N n m M fee : ℕ) (a : FieldSlot N.size→ProbeNumbers) : ℕ :=
  let W := columnWordWidth n m (columnBase k N) M
  columnsPrice k N n m a fee (300*(W+1)) (N.size.size+W+3)

def columnsEnvelope (N n m B M fee : ℕ) : ℕ := N.size+columnWordWidth n m B M+fee+20

private theorem columns_fixed_fee_cap (n B P : ℕ) (pos : 20≤P)
    (hn : n.size+3≤P) (hb : B.size≤P) (hb' : ((n+2)*B).size≤P) :
    columnFixedPrice n B ≤ 300*P^2 := by
  have sn := size_add n 2
  change (n+2).size≤max n.size 2+1 at sn
  have first : (n+2).size≤P := by omega
  have mid := Nat.mul_le_mul first (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hb) 60)
  have linear : P≤P^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left P (show 1≤P by omega)
  have prod : P*(64*P+60)=64*P^2+60*P := by ring
  rw [prod] at mid
  unfold columnFixedPrice
  omega

theorem columns_body_fee_le (k N n m M fee : ℕ) (a : FieldSlot N.size→ProbeNumbers)
    (fields : ∀ i,(a i).bad.natAbs.size≤M ∧ (a i).count.size≤M) :
    columnsBodyFee k N n m M fee a ≤ (k+N.size+2)^BitYSeed.exp column_base_fast+
      3000*(columnsEnvelope N n m (columnBase k N) M fee)^2 := by
  let B := columnBase k N
  let W := columnWordWidth n m B M
  let P := columnsEnvelope N n m B M fee
  let p := columnValue (columnFixed n B) (a none)
  let q := columnPrefix (columnFixed m B) a N.size
  have big : 20≤P := by unfold P columnsEnvelope; omega
  have P₂ : P≤P^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left P (show 1≤P by omega)
  have pd : N.size.size≤N.size := size_self _
  have nSize := size_add n 2
  have mSize := size_add m 2
  have t₁ := size_mul (n+2) B
  have t₂ := size_mul (m+2) B
  have t₃ := size_mul 2 B
  have t₄ := size_add 1 (2*B)
  have t₅ := column_padding_size B
  have t₆ := size_add p q
  have one : (1:ℕ).size=1 := rfl
  have two : (2:ℕ).size=2 := rfl
  rw [two] at nSize mSize t₃
  rw [one] at t₄
  obtain ⟨left,right⟩ := column_entry_sizes N n m B M a fields
  have pWidth : p.size≤W+2 := (left none).2
  have qWidth : q.size≤N.size.size+W+3 := column_prefix_width a (fun i => (right i).2) N.size
  have envelope : P=N.size+(n.size+m.size+B.size+M+10)+fee+20 := rfl
  have hb : B.size≤P := by omega
  have f₁ := columns_fixed_fee_cap n B P big (by omega) hb (by omega)
  have f₂ := columns_fixed_fee_cap m B P big (by omega) hb (by omega)
  have f₃ : columnPartPrice (columnFixed n B) (a none)≤300*P^2 :=
    (left none).1.trans (Nat.mul_le_mul_left _ ((show W+1≤P by unfold W columnWordWidth; omega).trans P₂))
  have foldUnit : fee+300*(W+1)+79*(N.size.size+W+3)+15*N.size.size+130 ≤ 500*P := by
    unfold W columnWordWidth
    omega
  have fold : (N.size+1)*(fee+300*(W+1)+79*(N.size.size+W+3)+15*N.size.size+130)≤500*P^2 :=
    (Nat.mul_le_mul (show N.size+1≤P by omega) foldUnit).trans_eq (by ring)
  have remainder : fee+38*N.size+150*B.size+15*(1+2*B).size+64*(2*B).size+15*p.size+64*q.size+
      15*(1+2*B+2).size+64*(p+q).size+900≤1000*P^2 := by
    unfold W columnWordWidth at pWidth qWidth
    omega
  unfold columnsBodyFee columnsPrice
  change (k+N.size+2)^BitYSeed.exp column_base_fast+columnFixedPrice n B+columnFixedPrice m B+
    fee+columnPartPrice (columnFixed n B) (a none)+(N.size+1)*(fee+300*(W+1)+79*(N.size.size+W+3)+15*N.size.size+130)+
    38*N.size+150*B.size+15*(1+2*B).size+64*(2*B).size+15*p.size+64*q.size+15*(1+2*B+2).size+64*(p+q).size+900≤_
  change _≤(k+N.size+2)^BitYSeed.exp column_base_fast+3000*P^2
  omega

variable {X : ℕ→Type}

theorem column_word_width_rate (k : ℕ) {n m M : Cost X}
    (hn : Rate 0 (fun N x => (n N x).size)) (hm : Rate 0 (fun N x => (m N x).size)) (hM : Rate 0 M) :
    Rate 0 (fun N x => columnWordWidth (n N x) (m N x) (columnBase k N) (M N x)) :=
  ((((hn.add hm).add (column_base_width_rate k)).add hM).add (Rate.c 10))

theorem columns_size_rate (k : ℕ) {n m M : Cost X} (a : ∀ N,X N→FieldSlot N.size→ProbeNumbers)
    (hn : Rate 0 (fun N x => (n N x).size)) (hm : Rate 0 (fun N x => (m N x).size)) (hM : Rate 0 M)
    (fields : ∀ᶠ N : ℕ in atTop,∀ x : X N,∀ i,((a N x i).bad.natAbs.size≤M N x) ∧ (a N x i).count.size≤M N x) :
    Rate 0 (fun N x => (BitPrivateInitializedSlot.columns k N (n N x) (m N x) (a N x)).size) := by
  refine (((Rate.bits.size).add (column_word_width_rate k hn hm hM)).add (Rate.c 10)).mono ?_
  filter_upwards [fields] with N h x
  exact columns_value_size_le k N _ _ _ _ (h x)

theorem columns_body_rate (k : ℕ) {n m M fee : Cost X} (a : ∀ N,X N→FieldSlot N.size→ProbeNumbers)
    (hn : Rate 0 (fun N x => (n N x).size)) (hm : Rate 0 (fun N x => (m N x).size))
    (hM : Rate 0 M) (bill : Rate 0 fee)
    (fields : ∀ᶠ N : ℕ in atTop,∀ x : X N,∀ i,((a N x i).bad.natAbs.size≤M N x) ∧ (a N x i).count.size≤M N x) :
    Rate 0 (fun N x => columnsBodyFee k N (n N x) (m N x) (M N x) (fee N x) (a N x)) := by
  have width := (((Rate.bits.add (column_word_width_rate k hn hm hM)).add bill).add (Rate.c 20))
  have base := (((Rate.c (X := X) k).add Rate.bits).add (Rate.c 2)).pow (BitYSeed.exp column_base_fast)
  refine (base.add ((Rate.c 3000).left (width.pow 2))).mono ?_
  filter_upwards [fields] with N h x
  exact columns_body_fee_le k N _ _ _ _ _ (h x)

end BitYPrivate
