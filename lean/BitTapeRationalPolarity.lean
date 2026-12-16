module

public import BitTapeRationalAdd
public import BitPublicRationalReserve

@[expose] public section

/-! The correction for each prime carries a nonpositive exponent,
while the sign and denominator carry nonnegative exponents. This
property is preserved by grouping for every reached or arbitrary
archive. Carrying a single magnitude per key is therefore exact. -/
namespace BitTape.Rational
open BitTape.Reduce (Stack L bank setup both idle row recBody output_eq row_size no_last header header_size row_form)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 700000
open LiteralPublicRational (Entry code combine sorted grouped)
open FifthSignedSourceWord (RationalKey)
open BitPublicRationalReserve (exponentMass exponent_member exponent_cons combine_mass combine_length)
open BitPublicBackendClock (keyWidths)
variable {w d N : ℕ} {a b : Entry} {xs : List Entry}

def negative : RationalKey → Bool
  | .prime _ => true
  | _ => false

def Proper (a : Entry) : Prop := if negative a.1 then a.2≤0 else 0≤a.2

theorem magnitude (ha : Proper a) (hb : Proper b) (eq : a.1=b.1) :
    (a.2+b.2).natAbs=a.2.natAbs+b.2.natAbs ∧ Proper (a.1,a.2+b.2) := by
  unfold Proper at *
  rw [←eq] at hb
  cases h : negative a.1 <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem correction (j m : ℕ) (p : MainInternalRequestLoop.Atom)
    (e : Entry) (mem : e ∈ FifthSignedSourceWord.correction j p) : Proper (e.1,(m:ℤ)*e.2) := by
  simp only [FifthSignedSourceWord.correction,List.mem_cons,List.mem_map] at mem
  rcases mem with rfl|rfl|⟨⟨a,b⟩,_,rfl⟩ <;> simp [Proper,negative]
  positivity

theorem entries (j : ℕ) (rs : PrivateWordProduct.Records) :
    ∀ a∈NativePhysicalExponents.entries j rs, Proper a := by
  induction rs with
  | nil => simp [NativePhysicalExponents.entries]
  | cons r rs ih =>
    intro e mem
    rw [NativePhysicalExponents.entries,List.mem_append] at mem
    rcases mem with hl|hr
    · obtain ⟨l,hm,hz⟩ := List.mem_flatten.mp hl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact correction j r.1.2 a v hv
    · exact ih e hr

def Fit (w d : ℕ) (xs : List Entry) : Prop :=
  (∀ a∈xs,code a.1<2^w ∧ Proper a) ∧ exponentMass xs < 2^d

theorem Fit.tail (h : Fit w d (a::xs)) : Fit w d xs := by
  have u := h.2
  rw [exponent_cons] at u
  exact ⟨fun x hx=>h.1 _ (List.mem_cons_of_mem _ hx),by omega⟩

theorem Fit.head (h : Fit w d (a::xs)) :
    code a.1<2^w ∧ Proper a ∧ a.2.natAbs<2^d :=
  ⟨(h.1 _ List.mem_cons_self).1,(h.1 _ List.mem_cons_self).2,
    (exponent_member _ _ List.mem_cons_self).trans_lt h.2⟩

theorem Fit.combined (h : Fit w d xs) : Fit w d (combine xs) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    have t := ih h.tail
    refine ⟨?_,(combine_mass _).trans_lt h.2⟩
    intro z hz
    rw [combine] at hz
    cases e : combine xs with
    | nil =>
      rw [e] at hz
      exact List.mem_singleton.mp hz ▸ h.1 a List.mem_cons_self
    | cons b bs =>
      rw [e] at hz t
      dsimp only at hz
      by_cases eq : code a.1=code b.1
      · rw [ite_eq_left eq] at hz
        rcases List.mem_cons.mp hz with rfl|later
        · exact ⟨h.head.1,(magnitude h.head.2.1 t.head.2.1 (RetainedColumnCodes.rational_injective eq)).2⟩
        · exact t.tail.1 _ later
      · rw [ite_eq_right eq] at hz
        rcases List.mem_cons.mp hz with rfl|later
        · exact h.1 _ List.mem_cons_self
        · exact t.1 _ later

theorem Fit.sorted (h : Fit w d xs) : Fit w d (LiteralPublicRational.sorted xs) :=
  ⟨fun e he=>h.1 e ((LiteralPublicRational.sorted_perm _).subset he),
    by rw [BitPublicRationalReserve.sorted_mass]; exact h.2⟩

theorem fit (h : ∀ a∈xs,Proper a) : Fit (keyWidths xs) (exponentMass xs).size xs :=
  ⟨fun e he=>⟨Nat.size_le.mp (BitPublicRationalReserve.keyWidths_fit xs e he),h _ he⟩,Nat.lt_size_self _⟩

end BitTape.Rational
#print axioms BitTape.Rational.entries
#print axioms BitTape.Rational.Fit.combined
