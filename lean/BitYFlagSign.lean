module

public import BitYFlagRational

@[expose] public section

/-! Signed homogeneous evaluation takes one pass over coefficient
addresses. Each atom contributes one bit to its record's parity. -/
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

open BitYMetadata (Vec elemBase elemInput elemI)
open BitYFeasible (Index)
open LiteralPublicFlags (evaluation occurrenceCount signCount)

theorem evaluate {a b : S→ℕ} (F : ∀ s,FieldIncidences.Form (n s+2))
    (degree : Num e w n) (d : Small w n)
    (cached : Fast e w (fun s=>BitYSetup.Field.fn (F s)))
    (bound : ∀ s i,(F s i).natAbs.size≤w s)
    (ha : Num e w a) (hb : Num e w b) :
    Signed e w (fun s=>evaluation (F s) (a s) (b s)) := by
  let count := fun s=>n s+2+1
  have len := (d.add (.const 2)).add (.const 1)
  let r := fun u : Index count=>u.1
  have h := elemBase e count w
  have idx := elemI e len
  have fee := (len.mul (((Small.const 15).mul len.bits).add (.const 30))).add (.const 20)
  have g : Signed (elemInput e count) (fun u=>w u.1) (fun u=>F u.1 u.2) :=
    ⟨Small.scale.mono (fun u=>bound _ _),
      request (Fast.bind r h cached) idx.fast (fee.pull r) (fun u=>BitYSetup.Field.read _ _)⟩
  have aa := (BitYMetadata.cast (ha.bind r h)).pow idx
    ((len.pull r).mono (fun u=>u.2.isLt.le))
  have bb := (BitYMetadata.cast (hb.bind r h)).pow
    (((degree.add (.const 2)).bind r h).sub idx)
    (((d.add (.const 2)).pull r).mono (fun _=>Nat.sub_le _ _))
  exact (Vec.ofFn (F:=fun s i=>F s i*(a s:ℤ)^i.val*(b s:ℤ)^(n s+2-i.val))
    ((degree.add (.const 2)).add (.const 1)) len ((g.mul aa).mul bb)).sum

theorem negBit {z : S→ℤ} (h : Signed e w z) :
    Fast e w (fun s=>T.bit (decide (z s<0))) := by
  apply (fstFast h.fast).output_eq
  intro s
  cases z s with
  | ofNat k => rw [decide_eq_false (show ¬ Int.ofNat k < 0 from not_lt.mpr (Int.natCast_nonneg _))]; rfl
  | negSucc k => rw [decide_eq_true (show Int.negSucc k < 0 by omega)]; rfl

theorem actual_height (r : Request) (i : Fin (r.degree+2+1)) :
    ((r.F.proposal r.j).form i).natAbs.size≤r.width := by
  have h := (parts (parts (parts r.here).2).2).2
  exact (Nat.le_succ _).trans (hit h (List.mem_finRange i))

theorem signEval : Signed AtInput AtWidth (fun z=>
    evaluation (z.src.src.F.proposal z.src.src.j).form z.a.point.1 z.a.point.2) := by
  have p := point (atoms records)
  exact evaluate (n:=fun z=>z.src.src.degree) _ (Link.number (Link.number Request.d))
    (Small.scale.mono (fun z=>(Nat.le_add_right _ 3).trans z.src.src.deg_le))
    (Link.lift (Link.lift Request.cached)) (fun z=>actual_height z.src.src) p.1 p.2

theorem filterCount (f : α→Bool) (xs : List α) :
    (((xs.filter f).length:ℕ):ZMod 2)=
      (xs.map fun a=>if f a then (1:ZMod 2) else 0).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases eq : f a <;> simp [eq,ih,add_comm]

theorem sign : Bit input width (fun r=>(signCount r.F r.j r.rs:ZMod 2)) := by
  simp only [signCount,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_mul,filterCount]
  exact sum records.seq _ (Coeff.mul two (castBit (mult records))
    (sum (atoms records).seq _ (digit (negBit signEval))))

theorem occurrence : Bit input width (fun r=>(occurrenceCount r.rs:ZMod 2)) := by
  simp only [occurrenceCount,Nat.cast_list_sum,List.map_map,Function.comp_def]
  exact sum records.seq _ (castBit ((mult records).mul (atoms records).seq.length))

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.sign
