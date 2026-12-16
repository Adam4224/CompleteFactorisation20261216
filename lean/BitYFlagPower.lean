module

public import BitYFlagIdeal
public import BitYArithmeticPowMod

@[expose] public section

/-! Euler tests at the cached probes, charged by the binary width of the
modulus. Powers are taken with modular reduction at every step. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
variable {S U α : Type} {e x y : S → T} {w n : S → ℕ}

open BitYPublic (RPair RAtom RWord RRecords)
open BitFlagScan (walk atom record pair hit length_le parts)

open BitYPre (Coeff Modulus)
open BitYMetadata (Signed)
open BitYSparseCode (xorCode xor_eval)

open Request (input width ordinal)

open BitYArithmetic
open LiteralPublicFlags (probeBit binary_pow)

theorem power {z : ∀s,ZMod (n s)} {k : S→ℕ} (ctx : Modulus e w n)
    (hz : Coeff e w n z) (hk : Num e w k) :
    Coeff e w n (fun s=>(z s)^(k s)) := by
  have b := Coeff.val ctx hz
  obtain ⟨p,_,hp,hp'⟩ := b.fast
  obtain ⟨q,_,hq,hq'⟩ := hk.fast
  obtain ⟨r,_,hr,hr'⟩ := ctx.num.fast
  have m := b.width.max ctx.num.width
  have mul := ((m.mul (((Small.const 64).mul m).add (.const 60))).add
    ((m.add m).mul (((Small.const 159).mul m).add (.const 192)))).add (.const 53)
  have fee := (hk.width.mul (((Small.const 2).mul mul).add (.const 42))).add (.const 414)
  refine ⟨.app (.app (.app powModCode p) q) r,_,((hp.add hq).add hr).add fee,?_⟩
  intro s ρ
  obtain ⟨_,h₁,e₁⟩ := hp' s ρ
  obtain ⟨_,h₂,e₂⟩ := hq' s ρ
  obtain ⟨_,h₃,e₃⟩ := hr' s ρ
  have a := powMod_counted e₁ e₂ e₃ (ctx.pos s)
  let : NeZero (n s) := ⟨(ctx.pos s).ne'⟩
  have eq : Nat.powMod (z s).val (k s) (n s)=((z s)^(k s)).val := by
    rw [Nat.powMod_def,←ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
  rw [eq] at a
  dsimp only
  rw [BitYPre.residue_pos (ctx.pos s)]
  exact BitYCost.Within.mono a (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) le_rfl)

theorem test {a b : S→ℕ} {z : ∀s,ZMod (n s)} (ctx : Modulus e w n)
    (hz : Coeff e w n z) (ha : Num e w a) (hb : Num e w b) :
    Fast e w (fun s=>.bit (probeBit ((a s:ZMod (n s))-(b s:ZMod (n s))*z s))) := by
  have v := Coeff.add ctx (Coeff.ofNat ctx ha) (Coeff.neg ctx (Coeff.mul ctx (Coeff.ofNat ctx hb) hz))
  have p := power ctx v (ctx.num.div (.const 2))
  have eq := Coeff.eq ctx p (Coeff.neg ctx (Coeff.one ctx))
  refine (BitYProbeCount.chooseBit (ctx.num.le_test (.const 2)) (.const .nil) eq).output_eq ?_
  intro s
  simp only [probeBit,decide_eq_true_eq,binary_pow,sub_eq_add_neg]
  split <;> rfl

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.test
