module

public import BitFlagRows

@[expose] public section

/-! Astra 6.2. Width of every label before cancellation, from the
source factor lists and the two initialized field indices. -/
namespace BitFlagLabelWidths
open NativeMixedLedger (Family FieldSlot slotID)
open NativePrintedExtras (MatrixKey)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom)
set_option autoImplicit false
set_option maxHeartbeats 1900000

def Sources (rs : Records) (w : ℕ) : Prop := ∀r∈rs,∀ a∈r.2,
  (∀pe∈a.rational,pe.1.size≤w) ∧ (∀pe∈a.algebraic,0<pe.1 ∧ pe.1.size≤w)

theorem corr (j w : ℕ) (a : Atom) (field : j.size≤w)
    (factors : ∀v∈a.rational,v.1.size≤w) (x : BitFlagEntries.Rat) (h : x∈FifthSignedSourceWord.correction j a) :
    BitArchiveKeys.rationalWidth x.1≤w := by
  simp only [FifthSignedSourceWord.correction,List.mem_cons,List.mem_map] at h
  rcases h with rfl|rfl|⟨p,hp,rfl⟩
  · exact Nat.zero_le _
  · exact field
  · exact factors p hp

theorem rats (rs : Records) (j w : ℕ) (field : j.size≤w) (src : Sources rs w)
    (x : BitFlagEntries.Rat) (h : x∈NativePhysicalExponents.entries j rs) : BitArchiveKeys.rationalWidth x.1≤w := by
  induction rs with
  | nil => cases h
  | cons r tl ih =>
    rw [NativePhysicalExponents.entries,List.mem_append] at h
    rcases h with hl|hr
    · obtain ⟨l,hm,hz⟩ := List.mem_flatten.mp hl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact corr j w a field (src r (List.mem_cons_self) a ha).1 v hv
    · exact ih (fun y hy=>src y (List.mem_cons_of_mem _ hy)) hr

theorem label {p : ℕ} (r : ZMod p) (w : ℕ) (pos : 0<p) (room : p.size≤w) :
    (RetainedColumnCodes.residue p r).size≤w := by
  cases p with
  | zero => omega
  | succ p => exact (Nat.size_le_size (ZMod.val_lt r).le).trans room

theorem idealAtom (bad : ℤ) (a : Atom) (ps : SmallPart.Factors) (w : ℕ)
    (src : ∀pe∈ps,0<pe.1 ∧ pe.1.size≤w) (z : BitFlagIdeal.Label) (inside : z∈LiteralPublicFlags.atomEntries bad a ps) :
    z.1.1.size≤w ∧ (RetainedColumnCodes.residue z.1.1 z.1.2).size≤w := by
  induction ps with
  | nil => cases inside
  | cons head tl ih =>
    obtain ⟨p,e⟩ := head
    have sub := ih (fun y hy=>src y (List.mem_cons_of_mem _ hy))
    simp only [LiteralPublicFlags.atomEntries] at inside
    split at inside
    · exact sub inside
    · rcases List.mem_cons.mp inside with eq|h
      · subst z
        have fits := src (p,e) (List.mem_cons_self)
        exact ⟨fits.2,label _ _ fits.1 fits.2⟩
      · exact sub h

theorem ideals (bad : ℤ) (rs : Records) (w : ℕ) (src : Sources rs w) (z : BitFlagIdeal.Label)
    (inside : z∈LiteralPublicFlags.rowIdeal bad rs) :
    z.1.1.size≤w ∧ (RetainedColumnCodes.residue z.1.1 z.1.2).size≤w := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp inside
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  exact idealAtom bad a _ w (src r hr a ha).2 v mem

theorem norms (rs : Records) (w : ℕ) (src : Sources rs w) (x : ℕ×ℕ) (inside : x∈LiteralPublicFlags.normEntries rs) : x.1.size≤w := by
  obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp inside
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp zl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain ⟨pe,hp,rfl⟩ := List.mem_map.mp zl
  exact ((src r hr a ha).2 pe hp).2

theorem actual {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) (priv : Bool) (w : ℕ)
    (field : (slotID j).size≤w) (probes : (F.probeCount j).size≤w) (src : Sources rs w)
    (x : MatrixKey F×ZMod 2) (mem : x∈(BitFlagEmission.emit A F j rs priv).1) : BitArchiveKeys.width F.probeCount x.1≤w := by
  rw [BitFlagEmission.emit_value] at mem
  simp only [LiteralPublicFlags.emit,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((((rat|ideal)|probe)|norm)|last)
  · obtain ⟨e,he,rfl⟩ := rat; exact rats rs _ w field src _ he
  · obtain ⟨e,he,rfl⟩ := ideal
    have v := ideals (F.bad j) rs w src e he
    exact max_le field (max_le v.1 v.2)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp probe
    exact max_le field ((Nat.size_le_size i.isLt.le).trans probes)
  · obtain ⟨e,he,rfl⟩ := norm; exact norms rs w src _ he
  · rcases last with rfl|rfl|rfl
    · exact field
    · exact Nat.zero_le _
    · exact Nat.zero_le _

end BitFlagLabelWidths
set_option linter.hashCommand false in
#print axioms BitFlagLabelWidths.actual
