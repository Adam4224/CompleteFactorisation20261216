module

public import BitYPublicRankUnit
public import BitYFlagBind

@[expose] public section

/-! Evaluate the generated packet-prefix parser against either the
short read or the exact rank and tail of the emitted word reader. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYPre (add_apply mul_apply pow_apply)
open BitYPublic.Transaction (width_counted widthFee)
open BitPrivateBudgetedRank (Strip width)
open BitSparsePacketReadClock (word word_slots)
open YPrograms.code.BitAuxiliaryPaidTrial (prefixPay)
set_option maxHeartbeats 4300000
set_option maxRecDepth 30000
noncomputable section

noncomputable def readBody := prefixPay.right.right.right
noncomputable def readAfter := readBody.right.left.right
noncomputable def readMap := readAfter.right.right

def optionWord (n : ℕ) : Option (KalaiExactCoin.Word n × List Bool) → T
  | none => .nil
  | some (x,z) => .pair (.pair (BitYCoin.digits n x) (.bits z)) .nil

def optionVal (n : ℕ) (r : Option (KalaiExactCoin.Word n × List Bool)) :=
  r.map fun z => ((⟨KalaiExactCoin.value n z.1,KalaiExactCoin.value_lt n z.1⟩ : Fin (2^n)),z.2)

noncomputable def readEnv (s : Strip) (e : T) (bits : List Bool) (cost : ℕ)
    (r : Option (KalaiExactCoin.Word (digits s) × List Bool)) :=
  push (.pair (optionWord (digits s) r) (num cost)) readAfter (.pair (.bits bits) (prefixClosure s e))

theorem value_run {n : ℕ} (w : KalaiExactCoin.Word n) {a b ρ : T} {i j : ℕ}
    (h : Within a ρ (num n) i) (x : Within b ρ (BitYCoin.digits n w) j) :
    Within (.app (.app YPrograms.code.KalaiExactCoin.value a) b) ρ
      (num (KalaiExactCoin.value n w)) (i+j+30*n+20) := by
  exact (Within.app (.app .lam h .lam) x (BitYCoin.decode_count n w _)).mono (by omega)

theorem map_run (s : Strip) (e : T) (bits : List Bool) (cost : ℕ)
    (r : Option (KalaiExactCoin.Word (digits s) × List Bool)) :
    ∃ y, Within readMap (readEnv s e bits cost r) y (30*digits s+430) ∧
      RRead (RF (2^digits s)) (optionVal (digits s) r) y := by
  cases r with
  | none =>
    have h := within_eval% readMap at (readEnv s e bits cost none) using []
    exact ⟨_,h.mono (by omega),rfl⟩
  | some x =>
    obtain ⟨w,t⟩ := x
    have h := within_eval% readMap at (readEnv s e bits cost (some (w,t))) using [value_run w]
    exact ⟨_,h.mono (by omega),_,rfl,_,_,rfl,rfl,bool_bits t⟩

def prefixTotal (s : Strip) (cost : ℕ) :=
  cost + widthFee s + 15*(width s).size + BitYArithmetic.powCost (width s+1) 2 +
    ((width s+1)^2).size * (64*(digits s).size+60) + 30*digits s + 800

theorem prefix_parser (s : Strip) (e : T) (bits : List Bool) (cost : ℕ)
    (reader : Within readBody.right.right (.pair (.bits bits) (prefixClosure s e))
      (.pair (optionWord (digits s) (word (digits s) bits).1) (num (word (digits s) bits).2)) cost) :
    ∃ y, Call (prefixClosure s e) (.bits bits)
        (.pair (num (BitAuxiliaryPaidTrial.prefixPay s (digits s) bits).1) y) (prefixTotal s cost) ∧
      RRead (RF (2^digits s)) (BitAuxiliaryPaidTrial.prefixPay s (digits s) bits).2 y := by
  let z := word (digits s) bits
  let env := readEnv s e bits z.2 z.1
  have repr : Floor.Strip.RStrip s (encode s) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have w := width_counted repr (idx 3 (encode s) (env:=env) rfl)
  have sq := pow_apply (add_apply w (Within.literal (y:=num 1))) (Within.literal (y:=num 2))
  have arg := idx 0 (.pair (optionWord (digits s) z.1) (num z.2)) (env:=env) rfl
  have pay := mul_apply sq (Within.app .lam arg Within.arg.right)
  obtain ⟨y,m,r⟩ := map_run s e bits z.2 z.1
  have app := Within.app (Within.app .lam pay .lam) m (Within.outer.left.mk Within.arg)
  have lim := Nat.mul_le_mul_left ((width s+1)^2).size
    (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.size_le_size (word_slots (digits s) bits))) 60)
  have h : (1:ℕ).size=1 := by decide
  exact ⟨y,Call.body ((Within.app .lam reader app).mono (by unfold prefixTotal z; omega)),r⟩

end
end BitYFlagLaunch
#print axioms BitYFlagLaunch.prefix_parser
