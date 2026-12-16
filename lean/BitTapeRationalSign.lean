module

public import BitTapeRationalPrepare

@[expose] public section

namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}

namespace Prepare

def signPrice (B n : ℕ) := 12*B+11*n+39
def signMem (B N : ℕ) (t o a r z y : L) :=
  bank B N [] o [] [] [] a r t [] z y

theorem neg_exec (big : 1<N) (B : ℕ) (t : L) :
    neg.Exec (finish B N t []) (signMem B N t [] [] (num N.size (-1:ZMod N).val) [] []) (6*N.size+11) := by
  let _ : NeZero N := ⟨by omega⟩
  let z := num N.size 0
  let y := num N.size 1
  let r := num N.size (-1:ZMod N).val
  have pos : 0<N.size := by
    have h := Nat.lt_size_self N
    by_contra! e
    rw [show N.size=0 by omega,pow_zero] at h
    omega
  have a : seed.Exec (finish B N t []) (signMem B N t [] [] [] z y) (Mod.Inv.Seed.price N.size) :=
    seedLink.invoke Mod.Inv.Seed.stopped (Mod.Inv.Seed.runs N pos)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have b : sub.Exec (signMem B N t [] [] [] z y) (signMem B N t [] [] r z y) (Mod.Sub.price N.size) := by
    have p := Mod.Sub.exec_residue (Nat.lt_size_self N) 0 1
    rw [ZMod.val_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt big,zero_sub] at p
    exact subLink.subrun p
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have c : (Block.clear Port.zero).Exec (signMem B N t [] [] r z y)
      (signMem B N t [] [] r [] y) (z.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have d : (Block.clear Port.one).Exec (signMem B N t [] [] r [] y)
      (signMem B N t [] [] r [] []) (y.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  refine (((a.seq b).seq c).seq d).mono ?_
  simp only [z,y,num_length,Mod.Inv.Seed.price,Mod.Sub.price];omega

theorem key_exec (B N : ℕ) (t r : L) :
    (initKey.seq pad).Exec (signMem B N t [] [] r [] [])
      (signMem B N t [] (num (B+B) (code .sign)) r [] []) (8*B+9) := by
  have h : initKey.Exec (signMem B N t [] [] r [] [])
      (signMem B N t [] (zeros B) r [] []) (3*(zeros B).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have g : pad.Exec (signMem B N t [] (zeros B) r [] [])
      (signMem B N t [] (zeros B++zeros B) r [] []) (2*(zeros B).length+3*(zeros B).length+4) :=
    padLink.invoke Pad.stopped (Pad.runs (zeros B) (zeros B))
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  rw [show code .sign=0 by rfl,num_zero,zeros,List.replicate_add]
  exact (h.seq g).mono (by rw [zeros_length];omega)

theorem sign_exec (F : Family N k) (big : 1<N) (B : ℕ) :
    sign.Exec (finish B N (Slot.table F B) []) (ready F B) (signPrice B N.size) := by
  let t := Slot.table F B
  let r := num N.size (-1:ZMod N).val
  let o := push (annotation F.keyResidue B .sign) []
  have h := (neg_exec big B t).seq (key_exec B N t r)
  have g : emit.Exec (signMem B N t [] (num (B+B) (code .sign)) r [] [])
      (signMem B N t (.last::o) [] [] [] []) (Header.price B N.size) :=
    emitLink.invoke Header.code_stopped (Header.run F B .sign rfl [])
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have a : Runs Skip.rule .take (fun _=>.last::o) .done (fun _=>o) 1 :=
    .one rfl (by intro i;cases i;rfl)
  have b : drop.Exec (signMem B N t (.last::o) [] [] [] []) (signMem B N t o [] [] [] []) 1 :=
    dropLink.invoke Skip.stopped a (by intro i;cases i;rfl) (by intro i;cases i;rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have c : flip.Exec (signMem B N t o [] [] [] []) (ready F B) (o.length+1) := by
    have q := Flip.run o []
    rw [show o.reverse++[]=annotation F.keyResidue B .sign by simp [o,push]] at q
    exact signLink.invoke Flip.stopped q
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  refine (((h.seq g).seq b).seq c).mono ?_
  simp only [o,push,List.append_nil,List.length_reverse,annotation_length,Header.price,signPrice]
  omega

end Prepare
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Prepare.sign_exec
