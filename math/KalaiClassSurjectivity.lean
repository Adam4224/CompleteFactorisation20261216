module

public import KalaiClassDistinct
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-! Astra 6.2. Integral representatives in the actual negative quadratic
order, chosen by the least positive rational integer in the class. -/

noncomputable section
namespace KalaiClassSurjectivity
open KalaiAcceptedIdeal
open scoped nonZeroDivisors Classical

variable {D : ℤ} [IsDomain (Zsqrtd D)]
local notation "R" => Zsqrtd D
local notation "F" => FractionalIdeal (Zsqrtd D)⁰ (FractionRing (Zsqrtd D))

private def fieldUnit (z : R) (hz : z ≠ 0) : (FractionRing R)ˣ :=
  Units.mk0 (algebraMap R (FractionRing R) z)
    (fun h => hz ((IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm)))

private theorem principal_value (z : R) (hz : z ≠ 0) :
    ((toPrincipalIdeal R (FractionRing R) (fieldUnit z hz) : Fˣ) : F) =
      (Ideal.span {z} : Ideal R) := by
  rw [coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]
  rfl

private theorem integral_class (T : Fˣ) :
    ∃ (I : Ideal R) (U : Fˣ), (U : F) = I ∧ ClassGroup.mk (FractionRing R) U = ClassGroup.mk (FractionRing R) T := by
  let I : F := T
  have hden := mem_nonZeroDivisors_iff_ne_zero.mp I.den.property
  let z := fieldUnit (D := D) (I.den : R) hden
  let U := T * toPrincipalIdeal R (FractionRing R) z
  refine ⟨I.num, U, ?_, (ClassGroup.mk_eq_mk.mpr ⟨z, rfl⟩).symm⟩
  rw [Units.val_mul, coe_toPrincipalIdeal, mul_comm]
  exact I.den_mul_self_eq_num'

private theorem equivalent_integral {I J : Ideal R} (T : Fˣ) (hT : (T : F) = I)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Ideal.span {x} * I = Ideal.span {y} * J) :
    ∃ U : Fˣ, (U : F) = J ∧ ClassGroup.mk (FractionRing R) U = ClassGroup.mk (FractionRing R) T := by
  have hx' : IsUnit ((Ideal.span {x} : Ideal R) : F) :=
    principal_value x hx ▸ (toPrincipalIdeal R (FractionRing R) (fieldUnit x hx)).isUnit
  have hprod : IsUnit ((↑(Ideal.span {x} * I) : F)) := by
    rw [FractionalIdeal.coeIdeal_mul, ← hT]
    exact hx'.mul T.isUnit
  rw [h, FractionalIdeal.coeIdeal_mul] at hprod
  have hJ := isUnit_of_mul_isUnit_right hprod
  let U := hJ.unit
  have hU : (U : F) = J := IsUnit.unit_spec _
  exact ⟨U, hU, ((ClassGroup.mk_eq_mk_of_coe_ideal hT hU).mpr ⟨x, y, hx, hy, h⟩).symm⟩

private theorem positive_horizontal (hD : D < 0) (I : Ideal R) (T : Fˣ)
    (hT : (T : F) = I) :
    ∃ a : ℕ, 0 < a ∧ (a : R) ∈ I := by
  have hI : I ≠ ⊥ := by
    intro h
    apply Units.ne_zero T
    simp [hT, h]
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hn0 : 0 ≤ z.norm := Zsqrtd.norm_nonneg hD.le _
  have hpos : 0 < z.norm :=
    lt_of_le_of_ne hn0 (fun h => hn ((Zsqrtd.norm_eq_zero_iff hD z).mp h.symm))
  have htoNat : (0 : ℤ) < (z.norm.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hn0]
    exact hpos
  refine ⟨z.norm.toNat, Int.natCast_pos.mp htoNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0, Zsqrtd.norm_eq_mul_conj, mul_comm]
  exact I.mul_mem_left _ hz

private def ClassHasInteger (c : ClassGroup R) (a : ℕ) : Prop :=
  ∃ (I : Ideal R) (T : Fˣ), (T : F) = I ∧ ClassGroup.mk (FractionRing R) T = c ∧
    0 < a ∧ (a : R) ∈ I

private theorem exists_class_integer (hD : D < 0) (c : ClassGroup R) :
    ∃ a : ℕ, ClassHasInteger c a := by
  refine @ClassGroup.induction R (FractionRing R) _ _ _ _ _
    (fun c => ∃ a, ClassHasInteger c a) (fun T => ?_) c
  obtain ⟨I, U, hU, hc⟩ := integral_class T
  obtain ⟨a, ha, hmem⟩ := positive_horizontal hD I U hU
  exact ⟨a, I, U, hU, hc, ha, hmem⟩

private theorem horizontal_dvd {c : ClassGroup R} {a : ℕ}
    {I : Ideal R} {T : Fˣ} (hT : (T : F) = I) (hc : ClassGroup.mk (FractionRing R) T = c)
    (ha : 0 < a) (hmem : (a : R) ∈ I)
    (minimal : ∀ n : ℕ, ClassHasInteger c n → a ≤ n) {m : ℤ} (hm : (m : R) ∈ I) :
    (a : ℤ) ∣ m := by
  by_contra hn
  have hp : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hrem := Int.emod_nonneg m hp.ne'
  have hrempos : 0 < m % (a : ℤ) :=
    lt_of_le_of_ne hrem (fun h => hn (Int.dvd_of_emod_eq_zero h.symm))
  have hrem_lt := Int.emod_lt_of_pos m hp
  let k := (m % (a : ℤ)).toNat
  have hk : (k : ℤ) = m % (a : ℤ) := Int.toNat_of_nonneg hrem
  have hkmem : (k : R) ∈ I := by
    rw [← Int.cast_natCast, hk, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    exact I.sub_mem hm (I.mul_mem_right _ hmem)
  have hkpos : 0 < k := by dsimp [k]; omega
  have hmin := minimal k ⟨I, T, hT, hc, hkpos, hkmem⟩
  have hlt : k < a := by exact_mod_cast (hk.trans_lt hrem_lt)
  exact (Nat.not_lt.mpr hmin) hlt

private theorem divide_ideal (I : Ideal R) (p : ℤ)
    (hp : ∀ z ∈ I, p ∣ z.re ∧ p ∣ z.im) :
    ∃ J : Ideal R, I = Ideal.span {(p : R)} * J := by
  let J : Ideal R := Submodule.comap (LinearMap.mulLeft R (p : R)) I
  refine ⟨J, ?_⟩
  ext z
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · intro hz
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hp z hz
    let w : R := ⟨m, n⟩
    have hw : (p : R) * w = z := by
      apply Zsqrtd.ext
      · rw [Zsqrtd.re_smul]; exact hm.symm
      · rw [Zsqrtd.im_smul]; exact hn.symm
    exact ⟨w, by change (p : R) * w ∈ I; rwa [hw], hw⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw

private def imaginary : Zsqrtd D →ₗ[ℤ] ℤ :=
  ({ toFun := Zsqrtd.im, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    Zsqrtd D →+ ℤ).toIntLinearMap

private theorem minimal_im_one {c : ClassGroup R} {a : ℕ}
    {I : Ideal R} {T : Fˣ} (hT : (T : F) = I) (hc : ClassGroup.mk (FractionRing R) T = c)
    (ha : 0 < a) (hmem : (a : R) ∈ I)
    (minimal : ∀ n : ℕ, ClassHasInteger c n → a ≤ n) :
    ∃ r : ℤ, QuadraticIdeals.shift D r ∈ I := by
  let S : Ideal ℤ := (I.restrictScalars ℤ).map imaginary
  let g := Submodule.IsPrincipal.generator S
  have hdvd (z : R) (hz : z ∈ I) : g ∣ z.im :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd S).mp (Submodule.mem_map.mpr ⟨z, hz, rfl⟩)
  have hre (z : R) (hz : z ∈ I) : g ∣ z.re := by
    have h := hdvd ((Zsqrtd.sqrtd : R) * z) (I.mul_mem_left _ hz)
    simpa only [Zsqrtd.im_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, zero_mul, one_mul, zero_add]
      using h
  have hga : g ∣ (a : ℤ) := by simpa only [Zsqrtd.re_natCast] using hre (a : R) hmem
  have hgp : 0 < g.natAbs := by
    have hg0 : g ≠ 0 := by
      intro h
      have ha0 : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha.ne'
      exact ha0 (by simpa [h] using hga)
    exact Nat.pos_of_ne_zero (fun h => hg0 (Int.natAbs_eq_zero.mp h))
  have hg1 : g.natAbs = 1 := by
    by_contra! h
    obtain ⟨J, hJ⟩ := divide_ideal I (g.natAbs : ℤ) fun z hz =>
      ⟨Int.natAbs_dvd.mpr (hre z hz), Int.natAbs_dvd.mpr (hdvd z hz)⟩
    have hgcast : (g.natAbs : R) ≠ 0 := Nat.cast_ne_zero.mpr hgp.ne'
    have hscaled : Ideal.span {(1 : R)} * I = Ideal.span {(g.natAbs : R)} * J := by
      simpa only [Ideal.span_singleton_one, Ideal.top_mul, Int.cast_natCast] using hJ
    obtain ⟨U, hU, he⟩ := equivalent_integral T hT one_ne_zero hgcast hscaled
    obtain ⟨k, hka⟩ := Int.natAbs_dvd_natAbs.mpr hga
    have hak : a = g.natAbs * k := by simpa using hka
    have hk : 0 < k := by
      by_contra! hn
      have hk0 : k = 0 := by omega
      simp [hk0] at hak
      omega
    have hscaled_mem : (a : R) ∈ Ideal.span {(g.natAbs : R)} * J := by
      rwa [← hscaled, Ideal.span_singleton_one, Ideal.top_mul]
    obtain ⟨w, hw, heq⟩ := Ideal.mem_span_singleton_mul.mp hscaled_mem
    have hweq : w = (k : R) := by
      apply mul_left_cancel₀ hgcast
      rw [heq, ← Nat.cast_mul, ← hak]
    have hmin := minimal k ⟨J, U, hU, he.trans hc, hk, hweq ▸ hw⟩
    have hlt : k < a := calc
      k = 1 * k := (one_mul k).symm
      _ < g.natAbs * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
      _ = a := hak.symm
    exact (Nat.not_lt.mpr hmin) hlt
  have hgm : g ∈ S := Submodule.IsPrincipal.generator_mem S
  obtain ⟨z, hz, hi⟩ := Submodule.mem_map.mp hgm
  change z.im = g at hi
  have hsign : g = 1 ∨ g = -1 := Int.natAbs_eq_iff.mp hg1
  rcases hsign with h | h
  · refine ⟨z.re, ?_⟩
    have he : QuadraticIdeals.shift D z.re = z := by
      apply Zsqrtd.ext
      · rfl
      · exact (hi.trans h).symm
    rwa [he]
  · refine ⟨-z.re, ?_⟩
    have he : QuadraticIdeals.shift D (-z.re) = -z := by
      apply Zsqrtd.ext
      · rfl
      · change 1 = -z.im
        rw [hi, h, neg_neg]
    rw [he]
    exact I.neg_mem hz

private theorem centered_repr {c : ClassGroup R} {a : ℕ}
    {I : Ideal R} {T : Fˣ} (hT : (T : F) = I) (hc : ClassGroup.mk (FractionRing R) T = c)
    (ha : 0 < a) (hmem : (a : R) ∈ I)
    (minimal : ∀ n : ℕ, ClassHasInteger c n → a ≤ n) :
    ∃ r : ℤ, -(a : ℤ) < 2 * r ∧ 2 * r ≤ (a : ℤ) ∧
      (a : ℤ) ∣ r ^ 2 - D ∧ I = QuadraticIdeals.repr D a r := by
  obtain ⟨r₀, hr₀⟩ := minimal_im_one hT hc ha hmem minimal
  letI : NeZero a := ⟨ha.ne'⟩
  let r := (r₀ : ZMod a).valMinAbs
  have hrCast : (r : ZMod a) = (r₀ : ZMod a) := ZMod.coe_valMinAbs _
  have hcong : (a : ℤ) ∣ r - r₀ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, hrCast, sub_self]
  obtain ⟨k, hk⟩ := hcong
  have hshift : QuadraticIdeals.shift D r ∈ I := by
    have he : QuadraticIdeals.shift D r =
        QuadraticIdeals.shift D r₀ + (a : R) * (k : R) := by
      apply Zsqrtd.ext
      · simp only [QuadraticIdeals.shift, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_natCast,
          Zsqrtd.re_intCast, Zsqrtd.im_natCast, mul_zero, zero_mul, add_zero]
        linarith only [hk]
      · simp [QuadraticIdeals.shift]
    rw [he]
    exact I.add_mem hr₀ (I.mul_mem_right _ hmem)
  have hnorm : ((r ^ 2 - D : ℤ) : R) ∈ I := by
    have hn := I.mul_mem_left (star (QuadraticIdeals.shift D r)) hshift
    rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj] at hn
    simpa [QuadraticIdeals.shift, Zsqrtd.norm_def, pow_two] using hn
  have hdvd := horizontal_dvd hT hc ha hmem minimal hnorm
  have hcent := (r₀ : ZMod a).valMinAbs_mem_Ioc
  change -(a : ℤ) < r * 2 ∧ r * 2 ≤ (a : ℤ) at hcent
  refine ⟨r, by linarith only [hcent.1], by linarith only [hcent.2], hdvd, ?_⟩
  apply le_antisymm
  · intro z hz
    have he : z - (z.im : R) * QuadraticIdeals.shift D r =
        ((z.re - r * z.im : ℤ) : R) := by
      apply Zsqrtd.ext
      · simp [QuadraticIdeals.shift, mul_comm]
      · simp [QuadraticIdeals.shift]
    have h := I.sub_mem hz (I.mul_mem_left (z.im : R) hshift)
    rw [he] at h
    exact (QuadraticIdeals.coordinates D a r hdvd z).mpr
      (horizontal_dvd hT hc ha hmem minimal h)
  · exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
      ((Ideal.span_singleton_le_iff_mem _).mpr hshift)

private theorem swap_repr {a b : ℕ} {r : ℤ} (he : (a : ℤ) * (b : ℤ) = r ^ 2 - D) :
    Ideal.span {star (QuadraticIdeals.shift D r)} * QuadraticIdeals.repr D a r =
      Ideal.span {(a : R)} * QuadraticIdeals.repr D b (-r) := by
  let x := QuadraticIdeals.shift D r
  have hx : star x = -QuadraticIdeals.shift D (-r) := by
    apply Zsqrtd.ext <;> simp [x, QuadraticIdeals.shift]
  have hnorm : star x * x = (a : R) * (b : R) := by
    rw [mul_comm (star x), ← Zsqrtd.norm_eq_mul_conj]
    have hn : x.norm = (a : ℤ) * (b : ℤ) := by
      simpa [x, QuadraticIdeals.shift, Zsqrtd.norm_def, pow_two] using he.symm
    rw [hn, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  change Ideal.span {star x} * _ = _
  simp only [QuadraticIdeals.repr, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
  change Ideal.span {star x * (a : R)} ⊔ Ideal.span {star x * x} = _
  rw [hnorm, mul_comm (star x) (a : R), hx, mul_neg, Ideal.span_singleton_neg, sup_comm]

private theorem cancel_ideal_le {I A B : Ideal R} (T : Fˣ) (hT : (T : F) = I)
    (h : A * I ≤ B * I) : A ≤ B := by
  have hf := (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mpr h
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← hT] at hf
  have hi := mul_le_mul_right hf ((↑(T⁻¹) : F))
  have cancel (C : F) : (↑(T⁻¹) : F) * (C * (T : F)) = C := by
    have hOne : (↑(T⁻¹ * T) : F) = 1 := by simp
    calc
      _ = C * ((↑(T⁻¹) : F) * (T : F)) := by ac_rfl
      _ = C := by rw [← Units.val_mul, hOne, mul_one]
  rw [cancel, cancel] at hi
  exact (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mp hi

private theorem primitive_repr {a b : ℕ} {r : ℤ} (T : Fˣ)
    (hT : (T : F) = QuadraticIdeals.repr D a r) (he : (a : ℤ) * b = r ^ 2 - D) :
    Nat.gcd (Nat.gcd a (2 * r).natAbs) (b : ℤ).natAbs = 1 := by
  let g := Nat.gcd (Nat.gcd a (2 * r).natAbs) (b : ℤ).natAbs
  let x := QuadraticIdeals.shift D r
  let I := QuadraticIdeals.repr D a r
  have hga : g ∣ a :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgr : g ∣ (2 * r).natAbs :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgb : g ∣ b := by
    simpa only [g, Int.natAbs_natCast] using (Nat.gcd_dvd_right (Nat.gcd a (2 * r).natAbs) (b : ℤ).natAbs)
  obtain ⟨aa, haa⟩ := hga
  obtain ⟨rr, hrr⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hgr)
  obtain ⟨bb, hbb⟩ := hgb
  have haR : (a : R) = (g : R) * (aa : R) := by exact_mod_cast haa
  have hrR : ((2 * r : ℤ) : R) = (g : R) * (rr : R) := by exact_mod_cast hrr
  have hbR : (b : R) = (g : R) * (bb : R) := by exact_mod_cast hbb
  have hquad : x * x = ((2 * r : ℤ) : R) * x - (a : R) * (b : R) := by
    apply Zsqrtd.ext
    · change r * r + D * 1 * 1 =
        (2 * r) * r + D * 0 * 1 - ((a : ℤ) * (b : ℤ) + D * 0 * 0)
      nlinarith only [he]
    · change r * 1 + 1 * r = (2 * r) * 1 + 0 * r - ((a : ℤ) * 0 + 0 * (b : ℤ))
      ring
  have hxm : x ∈ I := (le_sup_right : Ideal.span {x} ≤ I)
    (Ideal.subset_span (Set.mem_singleton _))
  have ham : (a : R) ∈ I := (le_sup_left : Ideal.span {(a : R)} ≤ I)
    (Ideal.subset_span (Set.mem_singleton _))
  have hle : Ideal.span {x} * I ≤ Ideal.span {(g : R)} * I := by
    change Ideal.span {x} * (Ideal.span {(a : R)} ⊔ Ideal.span {x}) ≤ Ideal.span {(g : R)} * I
    rw [Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton]
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply Ideal.mem_span_singleton_mul.mpr
      refine ⟨(aa : R) * x, I.mul_mem_left _ hxm, ?_⟩
      rw [← mul_assoc, ← haR, mul_comm]
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply Ideal.mem_span_singleton_mul.mpr
      refine ⟨(rr : R) * x - (bb : R) * (a : R),
        I.sub_mem (I.mul_mem_left _ hxm) (I.mul_mem_left _ ham), ?_⟩
      rw [hquad, hrR, hbR]
      ring
  obtain ⟨w, hw⟩ := Ideal.span_singleton_le_span_singleton.mp (cancel_ideal_le T hT hle)
  have hg : (g : ℤ) ∣ (1 : ℤ) := by
    refine ⟨w.im, ?_⟩
    have hwi := congrArg (fun z : R => z.im) hw
    change 1 = (g : ℤ) * w.im + 0 * w.re at hwi
    simpa only [zero_mul, add_zero] using hwi
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using hg : (g : ℤ) ∣ ((1 : ℕ) : ℤ)))

private theorem class_eq_of_ideal (x : Accepted D) (T : Fˣ) (h : (T : F) = x.ideal) :
    x.classOf = ClassGroup.mk (FractionRing R) T := by
  have he : x.unitIdeal = T := Units.ext (x.integral_eq.trans h.symm)
  exact congrArg (fun T : Fˣ => ClassGroup.mk (FractionRing R) T) he

/-- Every invertible ideal class in the actual order has a representative
satisfying the sampler's primitive, centered, and tie tests. -/
theorem class_surjective (hD : D < 0) : Function.Surjective (Accepted.classOf (D := D)) := by
  intro c
  let hex := exists_class_integer hD c
  let a : ℕ := Nat.find hex
  have hmin : ∀ n : ℕ, ClassHasInteger c n → a ≤ n :=
    fun n hn => Nat.find_min' hex hn
  obtain ⟨I, T, hT, hc, ha, hmem⟩ := Nat.find_spec hex
  obtain ⟨r, hlo, hhi, ⟨k, hk⟩, hI⟩ := centered_repr hT hc ha hmem hmin
  have haZ : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hkpos : 0 < k := by
    by_contra! h
    have hprod := mul_nonpos_of_nonneg_of_nonpos haZ.le h
    linarith only [hD, sq_nonneg r, hk, hprod]
  let b := k.toNat
  have hbCast : (b : ℤ) = k := Int.toNat_of_nonneg hkpos.le
  have hb : 0 < b := Int.natCast_pos.mp (hbCast ▸ hkpos)
  have he : (a : ℤ) * (b : ℤ) = r ^ 2 - D := by rw [hbCast, ← hk]
  have hT' := hT.trans (congrArg (fun I : Ideal R => (I : F)) hI)
  have hstar : star (QuadraticIdeals.shift D r) ≠ 0 := by
    intro h
    have hi := congrArg (fun z : R => z.im) h
    change (-1 : ℤ) = 0 at hi
    omega
  have haR : (a : R) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  obtain ⟨U, hU, hUclass⟩ := equivalent_integral T hT' hstar haR (swap_repr he)
  have hbm : (b : R) ∈ QuadraticIdeals.repr D b (-r) :=
    (le_sup_left : Ideal.span {(b : R)} ≤ QuadraticIdeals.repr D b (-r))
      (Ideal.subset_span (Set.mem_singleton _))
  have hab : a ≤ b :=
    hmin b ⟨_, U, hU, hUclass.trans hc, hb, hbm⟩
  have habZ : (a : ℤ) ≤ b := by exact_mod_cast hab
  by_cases htie : (a : ℤ) = b ∧ r < 0
  · have hswap : (b : ℤ) * (a : ℤ) = (-r) ^ 2 - D := by nlinarith only [he]
    let x : Accepted D :=
      ⟨b, -r, a, hb, by linarith only [htie.1, htie.2, haZ],
        by linarith only [htie.1, hlo], hswap, htie.1.symm.le,
        fun _ => neg_nonneg.mpr htie.2.le, primitive_repr U hU hswap⟩
    exact ⟨x, (class_eq_of_ideal x U hU).trans (hUclass.trans hc)⟩
  · let x : Accepted D :=
      ⟨a, r, b, ha, hlo, hhi, he, habZ,
        fun h => le_of_not_gt (fun hr => htie ⟨h, hr⟩), primitive_repr T hT' he⟩
    exact ⟨x, (class_eq_of_ideal x T hT').trans hc⟩

def reduced_classes (hD : D < 0) : Accepted D ≃ ClassGroup R :=
  Equiv.ofBijective Accepted.classOf
    ⟨KalaiClassDistinct.class_injective hD.le, class_surjective hD⟩

theorem norm_unit_or_proper_divisor {N : ℕ} (hN : 4 < N)
    (x : Accepted (-(3 * (N : ℤ)))) :
    x.a.Coprime N ∨ (1 < Nat.gcd x.a N ∧ Nat.gcd x.a N < N ∧ Nat.gcd x.a N ∣ N) := by
  have hsmall : x.a < N := by
    by_contra! h
    have hcontra := (Nat.pow_le_pow_left h 2).trans x.leading_square_bound
    rw [pow_two] at hcontra
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hN (Nat.zero_lt_of_lt hN))) hcontra
  by_cases h : x.a.Coprime N
  · exact Or.inl h
  · have hp := Nat.gcd_pos_of_pos_left N x.positive
    have hne : Nat.gcd x.a N ≠ 1 := h
    exact Or.inr ⟨by omega, (Nat.gcd_le_left N x.positive).trans_lt hsmall, Nat.gcd_dvd_right _ _⟩

/-- The unit test is a factoring exit: a class can have a canonical
representative whose norm shares a proper divisor with the input. -/
theorem ramified_example :
    ∃ x : Accepted (-(3 * (35 : ℤ))), x.a = 5 ∧ Nat.gcd x.a 35 = 5 := by
  refine ⟨⟨5, 0, 21, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩, rfl, by decide⟩

end KalaiClassSurjectivity

#print axioms KalaiClassSurjectivity.class_surjective
#print axioms KalaiClassSurjectivity.reduced_classes
#print axioms KalaiClassSurjectivity.norm_unit_or_proper_divisor
#print axioms KalaiClassSurjectivity.ramified_example
