module

public import NativeProbeLiteralProposalLaw

@[expose] public section

/-! Astra 6.2. Literal fair binary words and the exact original product
law of one physically addressed prime/root proposal. -/
namespace NativeProbeFairBits

open PrivateVirtualUniform NativeProbeBinaryScalar NativeProbePrimeAddress
open NativeProbeLazyRoots NativeProbeLiteralProposal
open scoped Classical
set_option maxHeartbeats 2150000
set_option maxRecDepth 13000

abbrev Bits (w : ℕ) := Fin w→Bool

def oneBit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun k := decide (k.val=1)
  left_inv b := by cases b <;> decide
  right_inv k := by fin_cases k <;> decide

def noBits : Bits 0 ≃ Word 0 where
  toFun _ := 0
  invFun _ := Fin.elim0
  left_inv _ := by funext i; exact Fin.elim0 i
  right_inv k := by
    apply Fin.ext
    have h := k.isLt
    change k.val<1 at h
    change 0=k.val
    omega

def decode : (w : ℕ)→Bits w ≃ Word w
  | 0 => noBits
  | w+1 =>
    (NativeProbeFirstSuccess.splitTape (A:=Bool) w).trans
      ((Equiv.prodComm Bool (Bits w)).trans
        (((decode w).prodCongr oneBit).trans
          (finProdFinEquiv.trans (finCongr (pow_succ 2 w).symm))))

theorem decode_succ (w : ℕ) (t : Bits (w+1)) :
    (decode (w+1) t).val = (if t 0 then 1 else 0) + 2*(decode w (fun i=>t i.succ)).val := by
  change (oneBit (t 0)).val + 2*(decode w (fun i=>t i.succ)).val = _
  cases h : t 0 <;> simp [h,oneBit]

theorem uniform (w : ℕ) (test : Word w→Prop) :
    prob (fun t : Bits w=>test (decode w t))=prob test :=
  prob_equiv (decode w) test

def words (w attempts : ℕ) : (Fin attempts→Bits w) ≃ (Fin attempts→Word w) :=
  Equiv.piCongrRight (fun _=>decode w)

abbrev RawBits (e d b : ℕ) :=
  Bits (e-1) × ((Fin b→Bits (wordSize (2^e) d)) ×
    (Address d b d→Fin b→Bits (wordSize (2^e) d)))

def literal (e d b : ℕ) (he : 0<e) : RawBits e d b ≃ NativeProbeLiteralProposal.Tape (2^e) d b :=
  ((decode (e-1)).trans (binary e he)).prodCongr
    ((words (wordSize (2^e) d) b).prodCongr
      (Equiv.piCongrRight (fun _ : Address d b d=>words (wordSize (2^e) d) b)))

theorem literal_uniform (e d b : ℕ) (he : 0<e)
    (test : NativeProbeLiteralProposal.Tape (2^e) d b→Prop) :
    prob (fun t : RawBits e d b=>test (literal e d b he t))=prob test :=
  prob_equiv (literal e d b he) test

end NativeProbeFairBits
