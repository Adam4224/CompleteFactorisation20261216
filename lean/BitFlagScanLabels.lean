module

public import BitFlagSourceProfile

@[expose] public section

/-! Label widths for arbitrary input rows. At modulus zero the slope is
an integer multiplied by a sign, and its natural code needs one extra bit. -/
namespace BitFlagScan
open NativeMixedLedger (Family FieldSlot slotID)
open NativePrintedExtras (MatrixKey)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open BitFlagRowData
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem slope0 (x y : ℕ) :
    (RetainedColumnCodes.residue 0 ((x:ZMod 0)*(y:ZMod 0)⁻¹)).size ≤ x.size+1 := by
  change (Encodable.encode ((x:ℤ)*Int.sign (y:ℤ))).size ≤ _
  cases y with
  | zero =>
    rw [Nat.cast_zero,Int.sign_zero,mul_zero]
    exact Nat.zero_le _
  | succ y =>
    rw [show Int.sign ((y+1:ℕ):ℤ) = 1 by rfl,mul_one]
    change (2*x).size ≤ x.size+1
    apply Nat.size_le.mpr
    rw [pow_succ',Nat.mul_lt_mul_left (by decide : 0 < 2)]
    exact Nat.lt_size_self x

private theorem ideal (bad : ℤ) (a : Atom) (ps : SmallPart.Factors) (w : ℕ)
    (coord : a.point.1.size+1 ≤ w) (src : ∀ pe ∈ ps, pe.1.size ≤ w)
    (z : BitFlagIdeal.Label) (inside : z ∈ LiteralPublicFlags.atomEntries bad a ps) :
    z.1.1.size ≤ w ∧ (RetainedColumnCodes.residue z.1.1 z.1.2).size ≤ w := by
  induction ps with
  | nil => cases inside
  | cons head tl ih =>
    obtain ⟨p,e⟩ := head
    have sub := ih (fun y hy => src y (List.mem_cons_of_mem _ hy))
    simp only [LiteralPublicFlags.atomEntries] at inside
    split at inside
    · exact sub inside
    · rcases List.mem_cons.mp inside with eq|h
      · subst z
        have fits : p.size ≤ w := src (p,e) List.mem_cons_self
        refine ⟨fits, ?_⟩
        cases p with
        | zero => exact (slope0 _ _).trans coord
        | succ p => exact BitFlagLabelWidths.label _ _ (Nat.succ_pos _) fits
      · exact sub h

private theorem label {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k)
    (rs : Records) (priv : Bool) (n : ℕ) (words : Words rs n n)
    (coord : ∀ r ∈ rs, ∀ a ∈ r.2, a.point.1.size+1 ≤ n)
    (field : (slotID j).size ≤ n) (probes : (F.probeCount j).size ≤ n)
    (x : MatrixKey F × ZMod 2) (mem : x ∈ (BitFlagEmission.emit A F j rs priv).1) :
    BitArchiveKeys.width F.probeCount x.1 ≤ n := by
  rw [BitFlagEmission.emit_value] at mem
  simp only [LiteralPublicFlags.emit,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((((rat|id)|probe)|norm)|last)
  · obtain ⟨e,he,rfl⟩ := rat
    clear coord
    induction rs with
    | nil => cases he
    | cons r tl ih =>
      rw [NativePhysicalExponents.entries,List.mem_append] at he
      rcases he with hl|hr
      · obtain ⟨l,hm,hz⟩ := List.mem_flatten.mp hl
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        exact BitFlagLabelWidths.corr _ n a field
          (fun pe hp => (((words r List.mem_cons_self).2.2 a ha).2.2 pe hp).1) v hv
      · exact ih (fun y hy => words y (List.mem_cons_of_mem _ hy)) hr
  · obtain ⟨e,he,rfl⟩ := id
    obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    have z := ideal (F.bad j) a _ n (coord r hr a ha)
      (fun pe hp => (((words r hr).2.2 a ha).1.2.2.2 pe hp).1) v mem
    exact max_le field (max_le z.1 z.2)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp probe
    exact max_le field ((Nat.size_le_size i.isLt.le).trans probes)
  · obtain ⟨e,he,rfl⟩ := norm
    obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp zl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨pe,hp,rfl⟩ := List.mem_map.mp zl
    exact (((words r hr).2.2 a ha).1.2.2.2 pe hp).1
  · rcases last with rfl|rfl|rfl
    · exact field
    · exact Nat.zero_le _
    · exact Nat.zero_le _

open BitFlagEmitterProfile

theorem local_bound {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k)
    (rs : Records) (priv : Bool) (n : ℕ) (one : 1 ≤ n)
    (size : rs.length ≤ n) (words : Words rs n n)
    (coord : ∀ r ∈ rs, ∀ a ∈ r.2, a.point.1.size+1 ≤ n)
    (field : (slotID j).size ≤ n) (count : (F.probeCount j).size ≤ n)
    (bad : (F.bad j).natAbs.size ≤ n) (primes : ∀ i : F.Probe j, (F.probes j i).p.size ≤ n)
    (coeff : (BitFlagHeight.coefficient (F.proposal j).form).size ≤ n)
    (xy : (BitFlagSignCost.maxCoord rs).size ≤ n)
    (level : F.level j+2 ≤ n) (num : F.probeCount j ≤ n) :
    BitFlagArchiveProfile.RowRoom A F j rs priv (outputCount n n) n (cap A n n n n) := by
  have out : outputCount n (F.probeCount j) ≤ outputCount n n := by unfold outputCount; omega
  have cost : cap A (F.level j+2) n (F.probeCount j) n ≤ cap A n n n n := by
    have sd := Nat.size_le_size (Nat.succ_le_succ level)
    unfold cap tailCost BitFlagSignPrice.cap BitFlagSignPrice.fee BitFlagAtom.wordBill
    gcongr
  by_cases pos : ∀ r ∈ rs, ∀ a ∈ r.2, ∀ pe ∈ a.algebraic, 0 < pe.1
  · have h := BitFlagSourceProfile.local_room A F j rs priv n n one size words pos
      field count bad primes coeff xy
    exact ⟨h.1.trans cost,h.2.1.trans out,h.2.2⟩
  · have h := BitFlagEmitterProfile.actual A F j rs priv n n one size words bad primes coeff xy
    exact ⟨h.1.trans cost,h.2.trans out,label A F j rs priv n words coord field count⟩

end BitFlagScan
set_option linter.hashCommand false in
#print axioms BitFlagScan.local_bound
