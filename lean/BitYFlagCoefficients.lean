module

public import BitYFlagVolume
public import BitYProbeCountForm

@[expose] public section

/-! Numeric column keys and their binary weights. A represented
weight is its actual value modulo two. -/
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

open BitYPre (Coeff Modulus)
open BitYMetadata (Signed)
open BitYSparseCode (xorCode xor_eval)

variable {a b : S→ℕ}

theorem pairing (ha : Num e w a) (hb : Num e w b) :
    Num e w (fun s=>Nat.pair (a s) (b s)) :=
  ((ha.add (.const 1)).branch hb ((hb.mul hb).add ha) (((ha.mul ha).add ha).add hb)).eq
    (by intro s; unfold Nat.pair; split_ifs <;> omega)

abbrev Bit (e : S→T) (w : S→ℕ) := Coeff e w (fun _=>2)
theorem two : Modulus e w (fun _=>2) := ⟨fun _=>by decide,.const 2⟩
theorem castBit (h : Num e w a) : Bit e w (fun s=>(a s:ZMod 2)) := Coeff.ofNat two h
theorem intBit {z : S→ℤ} (h : Signed e w z) :
    Bit e w (fun s=>(z s:ZMod 2)) := BitYProbeCount.coeff_int two h
theorem one : Bit e w (fun _=>1) := Coeff.one two
theorem digit {c : S→Bool} (h : Fast e w (fun s=>.bit (c s))) :
    Bit e w (fun s=>if c s then 1 else 0) := by
  refine ⟨(BitYProbeCount.chooseBit h (Fast.const (residue 2 1)) (Fast.const (residue 2 0))).output_eq fun s=>?_⟩
  cases c s <;> rfl

def parityBody : T :=
  .branch .arg (.literal .nil) (xorCode (.fst .arg) (.app .self (.snd .arg)))

theorem parity_run (xs : List (ZMod 2)) (ρ : T) :
    Within parityBody (push (packList (xs.map (residue 2))) parityBody ρ)
      (residue 2 xs.sum) (xs.length*16+6) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons a xs ih =>
    let arg := T.pair (residue 2 a) (packList (xs.map (residue 2)))
    have u : Within .arg (push arg parityBody ρ) arg 2 := .arg
    rw [List.sum_cons]
    exact (u.yes (xor_eval (a:=a) (b:=xs.sum) rfl rfl u.left
      (Within.app .self u.right ih))).mono (by rw [List.length_cons,Nat.succ_mul]; omega)

theorem parity {xs : S→List (ZMod 2)}
    (h : Block e w (fun s=>(xs s).map (residue 2))) : Bit e w (fun s=>(xs s).sum) := by
  obtain ⟨p,_,hp,run⟩ := h.fast
  have len : Small w (fun s=>(xs s).length) := h.len.mono (by simp)
  exact ⟨.app (.lam parityBody) p,_,
    (((Small.const 1).add hp).add ((len.mul (.const 16)).add (.const 6))).add (.const 1),
    fun s c=>.app .lam (run s c) (parity_run _ _)⟩

variable {R : Rel α} {xs : S→List α}
theorem sum (h : Sequence R e w xs) (f : S→α→ZMod 2)
    (each : Bit (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>f r.src r.a)) :
    Bit e w (fun s=>((xs s).map (f s)).sum) := by
  apply parity
  simp only [List.map_map]
  exact Block.map h _ each.fast

def entry (v : ℕ) (a : ZMod 2) := T.pair (num v) (residue 2 a)

theorem item {v : S→ZMod 2} (ha : Num e w a) (hv : Bit e w v) :
    Fast e w (fun s=> entry (a s) (v s)) := ha.fast.pair hv.fast

theorem Link.signed {z : S→ℤ} (h : Signed e w z) :
    Signed (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>z r.src) :=
  h.bind Link.src Link.parent

theorem Link.bit {z : S→ZMod 2} (h : Bit e w z) :
    Bit (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>z r.src) :=
  ⟨Link.lift h.fast⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.sum
