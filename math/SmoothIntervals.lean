module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. A deterministic divisor cover for the all-angle smoothness estimate. -/

open Finset
namespace SmoothIntervals

def smooth (y n : ℕ) := n ∈ Nat.smoothNumbers (y+1)

theorem crossingDivisor {y L n : ℕ} (hL : 0<L) (hn : L<n) (hs : smooth y n) :
    ∃ d, d ∣ n ∧ smooth y d ∧ 0<d ∧ d≤L ∧ L<d*y := by
  classical
  have someDiv : ∃ e : ℕ, e ∣ n ∧ L<e := ⟨n,dvd_rfl,hn⟩
  let e := Nat.find someDiv
  obtain ⟨hen,hle⟩ := Nat.find_spec someDiv
  change e ∣ n at hen
  change L<e at hle
  let p := e.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pe : p ∣ e := Nat.minFac_dvd e
  let d := e/p
  have ed : d*p=e := Nat.div_mul_cancel pe
  have de : d ∣ e := ⟨p,ed.symm⟩
  have pos : 0<d := Nat.pos_of_ne_zero (fun z => by
    rw [z,zero_mul] at ed
    exact (hL.trans hle).ne' ed.symm)
  have dy : d≤L := by
    by_contra h
    have smaller : d<e := Nat.div_lt_self (by omega) hp.one_lt
    exact Nat.find_min someDiv smaller ⟨de.trans hen,by omega⟩
  have py : p ≤ y := by
    have hy := Nat.mem_smoothNumbers'.mp hs p hp (pe.trans hen)
    omega
  exact ⟨d,de.trans hen,Nat.mem_smoothNumbers_of_dvd hs (de.trans hen),pos,dy,
    hle.trans_le (ed.symm.le.trans (Nat.mul_le_mul_left d py))⟩

def candidates (y a L : ℕ) : Finset ℕ :=
  (Ioc a (a+L)).filter (fun n => n ∈ Nat.smoothNumbers (y+1))

def divisors (y L : ℕ) : Finset ℕ :=
  (Nat.smoothNumbersUpTo L (y+1)).filter (fun d => L<d*y)

def multiples (a L d : ℕ) : Finset ℕ := (Ioc a (a+L)).filter (d ∣ ·)

theorem divisorCover (y a L : ℕ) (hL : 0<L) : candidates y a L ⊆
    Nat.smoothNumbersUpTo L (y+1) ∪ (divisors y L).biUnion (multiples a L) := by
  intro n hn
  obtain ⟨interval,hs⟩ := mem_filter.mp hn
  by_cases h : n≤L
  · exact mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr ⟨h,hs⟩)
  · obtain ⟨d,hd,hds,_,dl,ldy⟩ := crossingDivisor hL (lt_of_not_ge h) hs
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_filter.mpr
      ⟨Nat.mem_smoothNumbersUpTo.mpr ⟨dl,hds⟩,ldy⟩,mem_filter.mpr ⟨interval,hd⟩⟩)

theorem multiplesBound (a L d : ℕ) (hd : 0<d) : (multiples a L d).card ≤ L/d+1 := by
  have sub : multiples a L d ⊆ (Ioc (a/d) ((a+L)/d)).image (d*·) := by
    intro n hn
    obtain ⟨intr,dvd⟩ := mem_filter.mp hn
    obtain ⟨l,u⟩ := mem_Ioc.mp intr
    obtain ⟨j,hj⟩ := dvd
    subst n
    exact mem_image.mpr ⟨j,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using l),
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using u)⟩,rfl⟩
  have top : (a+L)/d ≤ a/d+L/d+1 := by
    by_cases small : a%d+L%d<d
    · rw [Nat.add_div_eq_of_add_mod_lt small]; omega
    · rw [Nat.add_div_eq_of_le_mod_add_mod (Nat.le_of_not_gt small) hd]
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Ioc] at h
  exact h.trans (Nat.sub_le_of_le_add (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using top))

theorem coverCount (y a L : ℕ) (hL : 0<L) : (candidates y a L).card ≤
    (Nat.smoothNumbersUpTo L (y+1)).card + ∑ d ∈ divisors y L,(L/d+1) := by
  apply (card_le_card (divisorCover y a L hL)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_biUnion_le).trans
  apply sum_le_sum
  intro d hd
  have ds := (Nat.mem_smoothNumbersUpTo.mp ((mem_filter.mp hd).1)).2
  exact multiplesBound a L d (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers ds))


private theorem divisorData {y L d : ℕ} (hd : d ∈ divisors y L) :
    0<d ∧ d≤L ∧ smooth y d ∧ L<d*y := by
  obtain ⟨small,cross⟩ := mem_filter.mp hd
  obtain ⟨bound,sm⟩ := Nat.mem_smoothNumbersUpTo.mp small
  exact ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm),bound,sm,cross⟩

/-- Only log2(y)+2 dyadic divisor bands can meet (L/y,L]. -/
theorem divisorBand {y L d : ℕ} (hL : 0<L) (hd : d ∈ divisors y L) :
    d.log2 ∈ Icc (L.log2-(y.log2+1)) L.log2 := by
  obtain ⟨pos,bound,_,cross⟩ := divisorData hd
  have l : d.log2 < L.log2+1 := (Nat.log2_lt pos.ne').mpr (bound.trans_lt Nat.lt_log2_self)
  have u : L.log2 < (d.log2+1)+(y.log2+1) := by
    apply (Nat.log2_lt hL.ne').mpr
    rw [pow_add]
    exact cross.trans (Nat.mul_lt_mul_of_lt_of_le Nat.lt_log2_self Nat.lt_log2_self.le (by positivity))
  exact mem_Icc.mpr ⟨by omega,by omega⟩

def smoothCount (y x : ℕ) : ℕ := (Nat.smoothNumbersUpTo x (y+1)).card

/-- Turn bounds for the ordinary smooth prefix counts into an interval bound,
with no distribution hypothesis concerning the position of the interval. -/
theorem fromPrefix (y a L : ℕ) (hy : 1≤y) (hL : 0<L) (R : ℝ) (hR : 0≤R)
    (density : ∀ t : ℕ, t≤2*L → L≤t*y → (smoothCount y t:ℝ) ≤ R*t) :
    ((candidates y a L).card:ℝ) ≤ R*L*(1+4*(y.log2+2:ℕ)) := by
  classical
  let bands := Icc (L.log2-(y.log2+1)) L.log2
  let ds := divisors y L
  let cost := fun d : ℕ => ((L/d+1:ℕ):ℝ)
  have oneBand (j : ℕ) : ∑ d ∈ ds.filter (fun d => d.log2=j), cost d ≤ 4*(R*L) := by
    let bucket := ds.filter (fun d => d.log2=j)
    change ∑ d ∈ bucket, cost d ≤ _
    by_cases empty : bucket = ∅
    · rw [empty,sum_empty]; positivity
    obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have hb (v : ℕ) (hv : v ∈ bucket) : v ∈ divisors y L ∧ v.log2=j := mem_filter.mp hv
    obtain ⟨hd0,_⟩ := hb d hd
    obtain ⟨_,dl,_,cross⟩ := divisorData hd0
    let w := 2^j
    have wp : 0<w := pow_pos (by decide : 0<2) _
    have wle (v : ℕ) (hv : v ∈ bucket) : w≤v := by
      obtain ⟨vm,vj⟩ := hb v hv
      simpa only [w,← vj] using Nat.log2_self_le (divisorData vm).1.ne'
    have upper (v : ℕ) (hv : v ∈ bucket) : v≤2*w := by
      have up : v < 2^(v.log2+1) := Nat.lt_log2_self
      rw [(hb v hv).2, pow_succ, Nat.mul_comm] at up
      exact up.le
    have lower := density (2*w) (Nat.mul_le_mul_left _ ((wle d hd).trans dl))
      (cross.le.trans (Nat.mul_le_mul_right _ (upper d hd)))
    have subs : bucket ⊆ Nat.smoothNumbersUpTo (2*w) (y+1) := fun v hv =>
      Nat.mem_smoothNumbersUpTo.mpr ⟨upper v hv,(divisorData (hb v hv).1).2.2.1⟩
    have card : (bucket.card:ℝ) ≤ R*(2*w) := by
      have fromSub : (bucket.card:ℝ) ≤ (smoothCount y (2*w):ℝ) := by
        exact_mod_cast card_le_card subs
      exact fromSub.trans (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using lower)
    have wp' : (0:ℝ)<w := by exact_mod_cast wp
    have each (v : ℕ) (hv : v ∈ bucket) : cost v ≤ 2*(L:ℝ)/w := by
      have data := divisorData (hb v hv).1
      have vp : (0:ℝ)<v := by exact_mod_cast data.1
      have uv : (v:ℝ)≤L := by exact_mod_cast data.2.1
      have wv : (w:ℝ)≤v := by exact_mod_cast wle v hv
      have k := (Nat.cast_div_le : ((L/v:ℕ):ℝ) ≤ (L:ℝ)/v)
      have q1 := (one_le_div vp).mpr uv
      have q2 := div_le_div_of_nonneg_left (Nat.cast_nonneg L : (0:ℝ)≤L) wp' wv
      dsimp only [cost]
      push_cast
      rw [mul_div_assoc]
      linarith
    calc
      _ ≤ ∑ _d ∈ bucket, 2*(L:ℝ)/w := sum_le_sum each
      _ = (bucket.card:ℝ)*(2*L/w) := by simp
      _ ≤ (R*(2*w))*(2*L/w) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by field_simp; ring
  have cover := coverCount y a L hL
  have cover' : ((candidates y a L).card:ℝ) ≤ smoothCount y L + ∑ d ∈ ds,cost d := by
    dsimp only [ds,cost,smoothCount]
    exact_mod_cast cover
  have cap := Finset.sum_fiberwise_of_maps_to (s := ds) (t := bands) (g := Nat.log2)
    (fun _ hv => divisorBand hL hv) cost
  have cnt : bands.card ≤ y.log2+2 := by
    dsimp only [bands]; rw [Nat.card_Icc]; omega
  have first := density L (by omega) (by simpa using Nat.mul_le_mul_left L hy)
  have second := (sum_le_sum fun j (_ : j ∈ bands) => oneBand j)
  rw [cap, sum_const,nsmul_eq_mul] at second
  have cnt' : (bands.card:ℝ)≤((y.log2:ℝ)+2) := by exact_mod_cast cnt
  have h := add_le_add first (second.trans (mul_le_mul_of_nonneg_right cnt' (by positivity)))
  push_cast
  exact (cover'.trans h).trans (le_of_eq (by ring))

/-- The dilation form of KeyBreak III (C.4), for positive integer intervals.
The scalar dilation input is the prefix inequality of Drappeau, Lemma 1(i). -/
theorem allAngleInterval (y a L X : ℕ) (hy : 1≤y) (hL : 0<L) (hX : 2*L≤X)
    (C rho gamma : ℝ) (hC : 0≤C) (hr : 0≤rho) (hg : 0≤gamma)
    (dilation : ∀ t : ℕ, 0<t → t≤X →
      (smoothCount y t:ℝ) ≤ C*rho*((X:ℝ)/t)^gamma*t) :
    ((candidates y a L).card:ℝ) ≤
      (C*rho*((X:ℝ)*y/L)^gamma)*L*(1+4*(y.log2+2:ℕ)) := by
  apply fromPrefix _ _ _ hy hL _ (by positivity)
  intro t top low
  have tp : 0<t := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at low; exact (Nat.not_le_of_gt hL) low)
  have tp' : (0:ℝ)<t := by exact_mod_cast tp
  have lp' : (0:ℝ)<L := by exact_mod_cast hL
  have low' : (L:ℝ)≤t*y := by exact_mod_cast low
  have rat : (X:ℝ)/t ≤ X*y/L := by
    apply (div_le_div_iff₀ tp' lp').mpr
    calc
      _ ≤ (X:ℝ)*(t*y) := mul_le_mul_of_nonneg_left low' (Nat.cast_nonneg _)
      _ = _ := by ring
  exact (dilation t tp (top.trans hX)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) rat hg) (mul_nonneg hC hr)) tp'.le)

#print axioms allAngleInterval
#print axioms crossingDivisor
#print axioms coverCount
end SmoothIntervals
