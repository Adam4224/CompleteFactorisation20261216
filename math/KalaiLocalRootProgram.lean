module

public import KalaiRamifiedRoots
public import KalaiBinaryRoots
public import KalaiTonelliSearch

@[expose] public section

/-! Astra 6.2. The literal prime-power branch dispatcher. A returned
description is executable and has exactly one index per actual root. -/

namespace KalaiLocalRootProgram
open KalaiRootCRT KalaiHenselRoot KalaiTonelli KalaiTonelliSearch KalaiRamifiedRoots

structure Code (D : ℤ) (q : ℕ) where
  size : ℕ
  pick : Fin size → ModularRoot D q
  exactPick : Function.Bijective pick

theorem Code.size_eq_count {D : ℤ} {q : ℕ} (c : Code D q) :
    c.size = count D q := by
  have h := Nat.card_congr (Equiv.ofBijective c.pick c.exactPick)
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

def noRoots {D : ℤ} {q : ℕ} (h : IsEmpty (ModularRoot D q)) : Code D q :=
  ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun r => (h.false r).elim⟩⟩

def zeroCode {p e : ℕ} (hp : p.Prime) {D : ℤ} (hD : (p : ℤ) ^ e ∣ D) : Code D (p ^ e) :=
  ⟨p ^ (e/2), zeroRoot hD, zero_root_bijective hp hD⟩

def binaryCode (D : ℤ) (e : ℕ) : Code D (2 ^ e) :=
  ⟨(KalaiBinaryRoots.roots D e).length, KalaiBinaryRoots.choose D e,
    KalaiBinaryRoots.choose_bijective D e⟩

def liftCode {p m t : ℕ} (hp : p.Prime) {D D' : ℤ} (heq : D = (p : ℤ)^(2*t) * D')
    (c : Code D' (p ^ m)) : Code D (p ^ (m+2*t)) := by
  let split : Fin (p ^ t * c.size) ≃ Fin (p ^ t) × Fin c.size := finProdFinEquiv.symm
  let f : Fin (p ^ t * c.size) → Fin (p ^ t) × ModularRoot D' (p ^ m) :=
    fun i => let j := split i; (j.1, c.pick j.2)
  have hf : Function.Bijective f :=
    ((Equiv.refl (Fin (p ^ t))).prodCongr (Equiv.ofBijective c.pick c.exactPick)).bijective.comp
      split.bijective
  exact ⟨p ^ t * c.size, (fun z => evenLift hp heq z.1 z.2) ∘ f,
    (even_lift_bijective hp heq).comp hf⟩

def signCode {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ} (hD : ¬(p : ℤ) ∣ D)
    (w : ModularRoot D p) (k : ℕ) : Code D (p ^ (k+1)) :=
  ⟨2, localRoot hp2 hD w k ∘ finTwoEquiv,
    (local_root_bijective hp2 hD w k).comp finTwoEquiv.bijective⟩

theorem euler_empty {p : ℕ} [Fact p.Prime] {D : ℤ} (hD : ¬(p : ℤ) ∣ D)
    (he : fastPow (D : ZMod p) (p/2) ≠ 1) (k : ℕ) : IsEmpty (ModularRoot D (p ^ (k+1))) := by
  have hD' : (D : ZMod p) ≠ 0 := fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  refine ⟨fun w => he ((euler_unit hD').mpr ?_)⟩
  have b := reduceRoot (Nat.succ_pos k) w
  exact ⟨b.val, by simpa [pow_two] using b.property.symm⟩

/-- Form the odd-prime unit description before drawing its sign index.
The cursor therefore consumes the nonresidue search before the outer
root-count coin and reserves the sign for later. -/
def prepareUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ) (hD : ¬(p : ℤ) ∣ D)
    (k blocks trials : ℕ) (bits : List Bool) : Option (Code D (p ^ (k+1))) × List Bool :=
  if he : fastPow (D : ZMod p) (p/2) = 1 then
    match search p blocks trials bits with
    | (none, tail) => (none, tail)
    | (some z, tail) => ((baseRoot p D z).map (fun w => signCode hp2 hD w k), tail)
  else (some (noRoots (euler_empty hD he k)), bits)

theorem prepare_unit_none (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ)
    (hD : ¬(p : ℤ) ∣ D) (k blocks trials : ℕ) (bits : List Bool) :
    (prepareUnit p hp2 D hD k blocks trials bits).1 = none ↔
      fastPow (D : ZMod p) (p/2) = 1 ∧ (search p blocks trials bits).1 = none := by
  by_cases he : fastPow (D : ZMod p) (p/2) = 1
  · have hD' : (D : ZMod p) ≠ 0 := fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
    have ha := (euler_unit hD').mp he
    cases hs : search p blocks trials bits with
    | mk opt tail =>
      cases opt with
      | none => simp [prepareUnit, he, hs]
      | some z =>
        have hg := search_good p blocks trials bits (congrArg Prod.fst hs)
        obtain ⟨w, hw⟩ := base_root_success p hp2 D z hD ha (good_nonzero hp2 hg)
          ((good_iff_nonsquare hp2 z).mp hg)
        simp [prepareUnit, he, hs, hw]
  · simp [prepareUnit, he]

/-- Prepare the physical root count and local index-to-root alignment.
A missing description is a capped nonresidue search, whereas a
description of size zero is the mathematically empty root set. -/
def prepare (p : ℕ) [Fact p.Prime] (D : ℤ) (e blocks trials : ℕ) (bits : List Bool) :
    Option (Code D (p ^ e)) × List Bool :=
  if hp2 : p = 2 then
    by subst p; exact (some (binaryCode D e), bits)
  else
    let v := strip p e D
    have facts : v.1 ≤ e ∧ D = (p : ℤ) ^ v.1 * v.2 ∧
        (v.1 < e → ¬(p : ℤ) ∣ v.2) := strip_spec p e D
    if hzero : v.1 = e then
      have hd : (p : ℤ)^e ∣ D := ⟨v.2, by simpa only [hzero] using facts.2.1⟩
      (some (zeroCode Fact.out hd), bits)
    else
      have hlt : v.1 < e := lt_of_le_of_ne facts.1 hzero
      have hunit := facts.2.2 hlt
      let t := v.1 / 2
      if ho : v.1 % 2 = 1 then
        let m := e - 2*t
        have hv : 2*t+1=v.1 := by dsimp [t]; omega
        have hm : 2 ≤ m := by dsimp [m]; omega
        have he : m+2*t=e := by dsimp [m]; omega
        have hf : D = (p : ℤ)^(2*t+1) * v.2 := by rw [hv]; exact facts.2.1
        let c := noRoots (odd_valuation_empty Fact.out hm hf hunit)
        (some (he ▸ c), bits)
      else
        let k := e - v.1 - 1
        have hv : 2*t=v.1 := by dsimp [t]; omega
        have he : k+1+2*t=e := by dsimp [k]; omega
        have hf : D = (p : ℤ)^(2*t)*v.2 := by rw [hv]; exact facts.2.1
        let next := prepareUnit p hp2 v.2 hunit k blocks trials bits
        (next.1.map fun c => he ▸ liftCode Fact.out hf c, next.2)

theorem prepare_count {p : ℕ} [Fact p.Prime] {D : ℤ} {e blocks trials : ℕ} {bits : List Bool}
    {c : Code D (p ^ e)} (h : (prepare p D e blocks trials bits).1 = some c) :
    (prepare p D e blocks trials bits).1.map Code.size = some (count D (p ^ e)) := by
  rw [h]
  exact congrArg some c.size_eq_count

theorem prepare_none (p : ℕ) [Fact p.Prime] (D : ℤ) (e blocks trials : ℕ) (bits : List Bool) :
    let v := strip p e D
    (prepare p D e blocks trials bits).1 = none ↔
      p ≠ 2 ∧ v.1 < e ∧ v.1 % 2 = 0 ∧ fastPow (v.2 : ZMod p) (p/2) = 1 ∧
        (search p blocks trials bits).1 = none := by
  dsimp only
  by_cases hp2 : p = 2
  · subst p
    simp [prepare]
  · by_cases hzero : (strip p e D).1 = e
    · simp [prepare, hp2, hzero]
    · have hlt : (strip p e D).1 < e := lt_of_le_of_ne (strip_spec p e D).1 hzero
      by_cases hodd : (strip p e D).1 % 2 = 1
      · simp [prepare, hp2, hzero, hodd]
      · have heven : (strip p e D).1 % 2 = 0 := by omega
        simp [prepare, hp2, hzero, hodd, hlt, heven, prepare_unit_none]

section Examples
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

example : (prepare 5 0 5 1 1 []).1.map Code.size = some 25 := by decide
example : (prepare 5 125 4 1 1 []).1.map Code.size = some 0 := by decide
example : (prepare 5 25 3 1 1 [false,true]).1.map Code.size = some 10 := by decide +kernel
example : (prepare 2 (-15) 4 1 1 []).1.map Code.size = some 4 := by decide
end Examples


end KalaiLocalRootProgram

#print axioms KalaiLocalRootProgram.Code.size_eq_count
#print axioms KalaiLocalRootProgram.prepare_unit_none
#print axioms KalaiLocalRootProgram.prepare_count

#print axioms KalaiLocalRootProgram.prepare_none
