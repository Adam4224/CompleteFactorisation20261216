module

public import KalaiHenselRoot
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

/-! Astra 6.2. The exact two binary lifts per retained root, and the
physical finite index for the 2-primary part of the sampler. -/

namespace KalaiBinaryRoots
open KalaiRootCRT

def children (D : ℤ) (e r : ℕ) : List ℕ :=
  [r, r + 2 ^ e].filter fun w => decide (((w : ℕ) : ZMod (2 ^ (e + 1))) ^ 2 = (D : ZMod (2 ^ (e + 1))))

/-- Begin at the unique root mod one. At each bit, keep just the two
possible lifts which pass the next congruence. -/
def roots (D : ℤ) : ℕ → List ℕ
  | 0 => [0]
  | e + 1 => (roots D e).flatMap (children D e)

theorem mem_children (D : ℤ) (e r w : ℕ) :
    w ∈ children D e r ↔ (w = r ∨ w = r + 2 ^ e) ∧
      (w : ZMod (2 ^ (e + 1))) ^ 2 = (D : ZMod (2 ^ (e + 1))) := by
  simp [children, List.mem_filter]

private theorem reduce_square (D : ℤ) (e w : ℕ)
    (h : (w : ZMod (2 ^ (e+1))) ^ 2 = (D : ZMod (2 ^ (e+1)))) :
    (w : ZMod (2 ^ e)) ^ 2 = (D : ZMod (2 ^ e)) := by
  let d : (2 : ℕ) ^ e ∣ 2 ^ (e+1) := by rw [pow_succ]; exact dvd_mul_right _ _
  have hc := congrArg (ZMod.castHom d (ZMod (2 ^ e))) h
  rwa [map_pow, map_natCast, map_intCast] at hc

theorem mem_roots (D : ℤ) (e w : ℕ) :
    w ∈ roots D e ↔ w < 2 ^ e ∧ (w : ZMod (2 ^ e)) ^ 2 = (D : ZMod (2 ^ e)) := by
  induction e generalizing w with
  | zero =>
    have triv : (w : ZMod 1) ^ 2 = (D : ZMod 1) := Subsingleton.elim _ _
    simp [roots, triv]
  | succ e ih =>
    rw [roots, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, hw⟩
      have hrlt := (ih r).mp hr |>.1
      obtain ⟨ha, hs⟩ := (mem_children D e r w).mp hw
      refine ⟨?_, hs⟩
      rw [pow_succ]
      rcases ha with rfl | rfl <;> omega
    · rintro ⟨hcut, hs⟩
      let m : ℕ := 2 ^ e
      have hm : 0 < m := by dsimp [m]; positivity
      let r := w % m
      have hrlt : r < m := Nat.mod_lt w hm
      have hr : r ∈ roots D e := by
        apply (ih r).mpr
        refine ⟨hrlt, ?_⟩
        dsimp only [r, m]
        rw [ZMod.natCast_mod]
        exact reduce_square D e w hs
      refine ⟨r, hr, (mem_children D e r w).mpr ⟨?_, hs⟩⟩
      have hql : w / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by
        rwa [pow_succ, mul_comm] at hcut)
      have hde := Nat.mod_add_div w m
      have hq : w/m = 0 ∨ w/m = 1 := by
        have h0 := Nat.zero_le (w/m)
        omega
      rcases hq with hq | hq
      · left
        rwa [hq, mul_zero, add_zero, eq_comm] at hde
      · right
        rwa [hq, mul_one, eq_comm] at hde

private theorem child_mod (D : ℤ) (e r w : ℕ) (hr : r < 2 ^ e) (hw : w ∈ children D e r) :
    w % 2 ^ e = r := by
  rcases ((mem_children D e r w).mp hw).1 with rfl | rfl
  · exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem roots_nodup (D : ℤ) (e : ℕ) : (roots D e).Nodup := by
  induction e with
  | zero => simp [roots]
  | succ e ih =>
    rw [roots, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro r _
      apply List.Nodup.filter
      simp
    · apply List.Pairwise.imp_of_mem _ ih
      intro r r1 hr hs hn
      apply List.disjoint_left.mpr
      intro w hw hws
      have hrlt := (mem_roots D e r).mp hr |>.1
      have hslt := (mem_roots D e r1).mp hs |>.1
      exact hn ((child_mod D e r w hrlt hw).symm.trans (child_mod D e r1 w hslt hws))

/-- Draw an actual list index, as opposed to enumerating all residues
modulo the prime power. -/
def choose (D : ℤ) (e : ℕ) (i : Fin (roots D e).length) : ModularRoot D (2 ^ e) :=
  ⟨(roots D e).get i, ((mem_roots D e _).mp (List.get_mem _ i)).2⟩

theorem choose_bijective (D : ℤ) (e : ℕ) : Function.Bijective (choose D e) := by
  letI : NeZero ((2 : ℕ) ^ e) := ⟨by positivity⟩
  refine ⟨?_, ?_⟩
  · intro i j h
    have hx := congrArg (fun w : ModularRoot D (2 ^ e) => w.val.val) h
    change (((roots D e).get i : ℕ) : ZMod (2 ^ e)).val =
      (((roots D e).get j : ℕ) : ZMod (2 ^ e)).val at hx
    rw [ZMod.val_natCast_of_lt ((mem_roots D e _).mp (List.get_mem _ i)).1,
      ZMod.val_natCast_of_lt ((mem_roots D e _).mp (List.get_mem _ j)).1] at hx
    exact (roots_nodup D e).get_inj_iff.mp hx
  · intro w
    have hm : w.val.val ∈ roots D e := (mem_roots D e _).mpr
      ⟨w.val.val_lt, by rw [ZMod.natCast_zmod_val]; exact w.property⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    refine ⟨i, Subtype.ext ?_⟩
    change (((roots D e).get i : ℕ) : ZMod (2 ^ e)) = w.val
    rw [hi, ZMod.natCast_zmod_val]

theorem actual_count (D : ℤ) (e : ℕ) :
    (roots D e).length = count D (2 ^ e) := by
  rw [count, ← Nat.card_congr (Equiv.ofBijective _ (choose_bijective D e)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem odd_rhs_at_most_four {D : ℤ} (hD : ¬(2 : ℤ) ∣ D) (e : ℕ) :
    (roots D e).length ≤ 4 := (actual_count D e).trans_le (KalaiPrimePowerRoots.binary_unit_count hD)

example : roots (-15) 4 = [1, 9, 5, 13, 3, 11, 7, 15].filter (fun w => decide (w % 8 = 1 ∨ w % 8 = 7)) := by decide

end KalaiBinaryRoots

#print axioms KalaiBinaryRoots.choose_bijective
#print axioms KalaiBinaryRoots.odd_rhs_at_most_four
