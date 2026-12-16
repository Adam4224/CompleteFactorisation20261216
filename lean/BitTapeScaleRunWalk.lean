module

public import BitTapeScaleRunRow
public import BitTapeScaleRunRewind
public import BitTapeScaleMathProd

@[expose] public section

/-! Run one prepared mask block per value. The cost carries the
exact history lengths through the induction, paying every rewind. -/
namespace BitTape.ScaleRun
set_option autoImplicit false
set_option maxRecDepth 4096

open ScaleMath (applyMasks applyBlocks)
variable {k : ℕ} {blocks : List Block} {xs : List Row}

def fee (w k : ℕ) := 3*w+k*(3*k+7)+11

theorem length_masks (ms : Block) (width : ∀ m∈ms, m.length=k) :
    (masks ms).length=ms.length*(k+1)+1 := by
  induction ms with
  | nil => simp [masks]
  | cons m ms ih =>
    rw [masks_cons,List.length_append,mask_length,width m List.mem_cons_self,
      ih (fun t h=>width t (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul ms.length]
    omega

theorem out_cons (w : ℕ) (x : Row) (xs : List Row) :
    output w (x::xs)=ready w x ++ output w xs := rfl

theorem length_ready (w : ℕ) (x : Row) : (ready w x).length=w+x.2.length+3 := by
  rw [ready,length_stage,Nat.zero_add]

theorem walk (w : ℕ) (same : blocks.length=xs.length)
    (square : ∀ ms∈blocks, ms.length=k ∧ ∀ m∈ms, m.length=k)
    (width : ∀ x∈xs, x.2.length=k) (a b o : List Cell) :
    Runs rule .start (bank (output w xs) (blocks.flatMap masks) a b o [])
      .done (setup (a.reverse++output w xs) (b.reverse++blocks.flatMap masks)
        (o.reverse++output w (applyBlocks blocks xs)))
      (a.length+b.length+o.length+4+xs.length*fee w k) := by
  induction blocks generalizing xs a b o with
  | nil =>
    cases xs with
    | nil => simpa [output,block,applyBlocks] using rewind_run a b o
    | cons => simp at same
  | cons ms blocks ih =>
    cases xs with
    | nil => simp at same
    | cons v xs =>
      obtain ⟨i,z⟩ := v
      have hz : z.length=k := width _ List.mem_cons_self
      obtain ⟨count,size⟩ := square ms List.mem_cons_self
      have r := row_run (z:=z) i w ms (fun m hm=>(size m hm).trans hz.symm)
        (output w xs) (blocks.flatMap masks) a b o []
      have next := ih (xs:=xs) (Nat.succ.inj same)
        (fun t h=>square t (List.mem_cons_of_mem _ h)) (fun x h=>width x (List.mem_cons_of_mem _ h))
        ((ready w (i,z)).reverse++a) ((masks ms).reverse++b)
        ((ready w (i,applyMasks ms z)).reverse++o)
      simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at next
      have eq : applyBlocks (ms::blocks) ((i,z)::xs) = (i,applyMasks ms z)::applyBlocks blocks xs := rfl
      rw [eq,out_cons,out_cons,List.flatMap_cons,List.length_cons]
      exact (r.trans next).mono (by
        simp only [List.length_append,List.length_reverse,length_masks ms size,length_ready,
          applyMasks,List.length_map,count,hz,Nat.succ_mul xs.length]
        unfold fee
        ring_nf
        omega)

theorem run (w : ℕ) (same : blocks.length=xs.length)
    (square : ∀ ms∈blocks, ms.length=k ∧ ∀ m∈ms, m.length=k)
    (width : ∀ x∈xs, x.2.length=k) :
    Runs rule .start (setup (output w xs) (blocks.flatMap masks) [])
      .done (setup (output w xs) (blocks.flatMap masks)
        (output w (applyBlocks blocks xs)))
      (4+xs.length*fee w k) :=
  walk w same square width [] [] []

end BitTape.ScaleRun
#print axioms BitTape.ScaleRun.run
