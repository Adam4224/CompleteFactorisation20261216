-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib
public import DZ436.P0247
public import DZ436.P0246
public import DZ436.P0249

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Heisenberg.FinitePolarizationAveraging
section






namespace DedekindZetaZeroFree.FinitePolarization

open scoped Classical commutatorElement

def IsIsotropic {V : Type*} [CommGroup V]
    (b : V →* (V →* rootsOfUnity 3 ℂ)) (L : Subgroup V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, b x y = 1

def IsMaximalIsotropic {V : Type*} [CommGroup V]
    (b : V →* (V →* rootsOfUnity 3 ℂ)) (L : Subgroup V) : Prop :=
  IsIsotropic b L ∧ ∀ M : Subgroup V, L ≤ M → IsIsotropic b M → M = L

def orthogonal {V : Type*} [CommGroup V] (b : V →* (V →* rootsOfUnity 3 ℂ))
    (L : Subgroup V) : Subgroup V :=
  ⨅ l : L, (b (l : V)).ker

lemma mem_orthogonal {V : Type*} [CommGroup V] {b : V →* (V →* rootsOfUnity 3 ℂ)}
    {L : Subgroup V} {x : V} : x ∈ orthogonal b L ↔ ∀ l : L, b (l : V) x = 1 := by
  simp [orthogonal]

lemma pairing_swap_inv {V : Type*} [CommGroup V] (b : V →* (V →* rootsOfUnity 3 ℂ))
    (halt : ∀ v : V, b v v = 1) (x y : V) : b y x = (b x y)⁻¹ := by
  have h := halt (y * x)
  simp only [map_mul, MonoidHom.mul_apply] at h
  simp only [halt, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem orthogonal_eq_of_isMaximalIsotropic {V : Type*} [CommGroup V]
    (b : V →* (V →* rootsOfUnity 3 ℂ)) (halt : ∀ v : V, b v v = 1) {L : Subgroup V}
    (hL : IsMaximalIsotropic b L) : orthogonal b L = L := by
  refine le_antisymm ?_ ?_
  · intro x hx
    by_contra hxL
    have hx' : ∀ l : L, b (l : V) x = 1 := mem_orthogonal.mp hx
    have hxiso : ∀ l ∈ L, ∀ n : ℤ, b l (x ^ n) = 1 := by
      intro l hl n
      rw [MonoidHom.map_zpow, hx' ⟨l, hl⟩, one_zpow]
    have h1 : ∀ m ∈ L, ∀ n : ℤ, b (x ^ n) m = 1 := by
      intro m hm n
      rw [pairing_swap_inv b halt m (x ^ n), hxiso m hm n, inv_one]
    have h2 : ∀ n p : ℤ, b (x ^ n) (x ^ p) = 1 := by
      intro n p
      rw [MonoidHom.map_zpow]
      have : b (x ^ n) x = 1 := by
        rw [pairing_swap_inv b halt x (x ^ n), MonoidHom.map_zpow, halt x, one_zpow, inv_one]
      rw [this, one_zpow]
    have hiso : IsIsotropic b (L ⊔ Subgroup.zpowers x) := by
      intro u hu v hv
      rw [Subgroup.mem_sup] at hu hv
      obtain ⟨l, hl, u', hu', rfl⟩ := hu
      obtain ⟨m, hm, v', hv', rfl⟩ := hv
      rw [Subgroup.mem_zpowers_iff] at hu' hv'
      obtain ⟨n, rfl⟩ := hu'
      obtain ⟨p, rfl⟩ := hv'
      simp only [map_mul, MonoidHom.mul_apply, hL.1 l hl m hm, hxiso l hl p, h1 m hm n, h2 n p,
        mul_one, one_mul]
    have hLM : L ⊔ Subgroup.zpowers x = L := hL.2 _ le_sup_left hiso
    exact hxL (hLM ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  · intro x hx
    rw [mem_orthogonal]
    intro l
    exact hL.1 (l : V) l.2 x hx

def preimageProjection {H V : Type*} [Group H] [CommGroup V]
    (π : H →* V) (A : Subgroup V) : A.comap π →* A where
  toFun a := ⟨π a, a.property⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

def inducedSpace {H : Type*} [Group H] (A : Subgroup H) (χ : A →* ℂˣ) :
    Submodule ℂ (H → ℂ) where
  carrier := {f | ∀ a : A, ∀ g : H, f ((a : H) * g) = (χ a : ℂ) * f g}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh a g
    simp only [Pi.add_apply, hf a g, hh a g, mul_add]
  smul_mem' := by
    intro c f hf a g
    simp only [Pi.smul_apply, smul_eq_mul, hf a g]
    ring

end DedekindZetaZeroFree.FinitePolarization

section

namespace DedekindZetaZeroFree.FinitePolarization

open scoped Classical commutatorElement

structure HeisenbergData (H V : Type*) [Group H] [CommGroup V] [Fintype V] where
  C : Subgroup H
  central : C ≤ Subgroup.center H
  π : H →* V
  quotient_surjective : Function.Surjective π
  quotient_kernel : π.ker = C
  exponent_three : ∀ v : V, v ^ 3 = 1
  ω : C →* ℂˣ
  faithful : Function.Injective ω
  pairing : V →* (V →* rootsOfUnity 3 ℂ)
  alternating : ∀ v : V, pairing v v = 1
  perfect : Function.Bijective pairing
  commutator_mem : ∀ x y : H, ⁅x, y⁆ ∈ C
  commutator_pairing : ∀ x y : H,
    ω ⟨⁅x, y⁆, commutator_mem x y⟩ = (pairing (π x) (π y) : ℂˣ)

structure PolarizationData {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) where
  L : Subgroup V
  N : Subgroup V
  maximal_L : IsMaximalIsotropic D.pairing L
  maximal_N : IsMaximalIsotropic D.pairing N
  χL : L.comap D.π →* ℂˣ
  χN : N.comap D.π →* ℂˣ
  central_L : ∀ a : L.comap D.π, ∀ ha : (a : H) ∈ D.C,
    χL a = D.ω ⟨(a : H), ha⟩
  central_N : ∀ a : N.comap D.π, ∀ ha : (a : H) ∈ D.C,
    χN a = D.ω ⟨(a : H), ha⟩
  agree_on_intersection : ∀ a : H, ∀ hL : D.π a ∈ L, ∀ hN : D.π a ∈ N,
    χL ⟨a, hL⟩ = χN ⟨a, hN⟩

abbrev PolarizationData.intersection {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    {D : HeisenbergData H V} (T : PolarizationData D) : Subgroup V := T.L ⊓ T.N

abbrev PolarizationIndex {V : Type*} [CommGroup V] (A J : Subgroup V) :=
  A ⧸ J.subgroupOf A

structure LiftSection {H V : Type*} [Group H] [CommGroup V]
    (π : H →* V) (A J : Subgroup V) where
  lift : PolarizationIndex A J → A.comap π
  represents : ∀ i : PolarizationIndex A J,
    QuotientGroup.mk (preimageProjection π A (lift i)) = i

theorem liftSection_nonempty {H V : Type*} [Group H] [CommGroup V]
    (π : H →* V) (hπ : Function.Surjective π) (A J : Subgroup V) :
    Nonempty (LiftSection π A J) := by
  classical
  have hproj : Function.Surjective (preimageProjection π A) := by
    intro a
    obtain ⟨h, hh⟩ := hπ (a : V)
    exact ⟨⟨h, by rw [Subgroup.mem_comap]; exact hh ▸ a.2⟩, by ext; exact hh⟩
  have hsurj : Function.Surjective
      (fun a : A.comap π => QuotientGroup.mk' (J.subgroupOf A) (preimageProjection π A a)) :=
    (QuotientGroup.mk'_surjective (J.subgroupOf A)).comp hproj
  exact ⟨{ lift := fun i => Function.surjInv hsurj i,
           represents := fun i => by
             simpa [QuotientGroup.coe_mk'] using Function.surjInv_eq hsurj i }⟩

private lemma term_congr {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (A B J : Subgroup V) (hJ : J = A ⊓ B)
    (χA : A.comap D.π →* ℂˣ) (χB : B.comap D.π →* ℂˣ)
    (hagree : ∀ a : H, ∀ hA : D.π a ∈ A, ∀ hB : D.π a ∈ B,
      χA ⟨a, hA⟩ = χB ⟨a, hB⟩)
    (f : inducedSpace (B.comap D.π) χB) (g : H) {x y : A.comap D.π}
    (h : QuotientGroup.mk' (J.subgroupOf A) (preimageProjection D.π A x) =
      QuotientGroup.mk' (J.subgroupOf A) (preimageProjection D.π A y)) :
    (χA y : ℂ)⁻¹ * (f : H → ℂ) ((y : H) * g) =
      (χA x : ℂ)⁻¹ * (f : H → ℂ) ((x : H) * g) := by
  rw [QuotientGroup.mk'_eq_mk'] at h
  obtain ⟨z, hz, hzy⟩ := h
  rw [Subgroup.mem_subgroupOf] at hz
  have hzAB : (z : V) ∈ A ⊓ B := by rw [← hJ]; exact hz
  obtain ⟨hzA, hzB⟩ := hzAB
  have hzv : (D.π (x : H)) * (z : V) = D.π (y : H) := by
    have h' := congrArg Subtype.val hzy
    simpa [preimageProjection] using h'
  set c : H := (y : H) * (x : H)⁻¹ with hc
  have hpc : D.π c = (z : V) := by
    rw [hc, map_mul, map_inv, ← hzv]
    rw [mul_comm (D.π (x : H)) (z : V), mul_assoc, mul_inv_cancel, mul_one]
  have hcA : D.π c ∈ A := by rw [hpc]; exact hzA
  have hcB : D.π c ∈ B := by rw [hpc]; exact hzB
  set cL : A.comap D.π := ⟨c, hcA⟩ with hcLdef
  set cN : B.comap D.π := ⟨c, hcB⟩ with hcNdef
  have hcLval : (cL : H) = c := by rw [hcLdef]
  have hcNval : (cN : H) = c := by rw [hcNdef]
  have hag : χA cL = χB cN := by
    rw [hcLdef, hcNdef]
    exact hagree c hcA hcB
  have hyx : (y : H) = c * (x : H) := by rw [hc]; group
  have hchi : χA y = χA cL * χA x := by
    have hy : y = cL * x := by
      apply Subtype.ext
      show (y : H) = (cL : H) * (x : H)
      rw [hcLval]
      exact hyx
    rw [hy, map_mul]
  have hf : (f : H → ℂ) ((y : H) * g) = (χB cN : ℂ) * (f : H → ℂ) ((x : H) * g) := by
    have h := f.property cN ((x : H) * g)
    rw [hcNval, ← mul_assoc, ← hyx] at h
    exact h
  rw [hchi, hf]
  have hvu : (↑(χA cL * χA x) : ℂ) = (χA cL : ℂ) * (χA x : ℂ) := by simp
  rw [hvu, show (χB cN : ℂ) = (χA cL : ℂ) from by rw [hag]]
  have hne : (χA cL : ℂ) ≠ 0 := Units.ne_zero _
  have hne2 : (χA x : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

noncomputable def countingAverage {H V : Type*} [Group H] [CommGroup V]
    [Fintype V] (π : H →* V) (A J : Subgroup V) (χ : A.comap π →* ℂˣ)
    (r : LiftSection π A J) (f : H → ℂ) (g : H) : ℂ :=
  ∑ i : PolarizationIndex A J, (χ (r.lift i) : ℂ)⁻¹ * f ((r.lift i : H) * g)

noncomputable def probabilityAverage {H V : Type*} [Group H] [CommGroup V]
    [Fintype V] (π : H →* V) (A J : Subgroup V) (χ : A.comap π →* ℂˣ)
    (r : LiftSection π A J) (f : H → ℂ) (g : H) : ℂ :=
  (Fintype.card (PolarizationIndex A J) : ℂ)⁻¹ *
    ∑ i : PolarizationIndex A J, (χ (r.lift i) : ℂ)⁻¹ * f ((r.lift i : H) * g)

private theorem average_left_covariant {H V : Type*} [Group H] [CommGroup V]
    [Fintype V] (D : HeisenbergData H V) (A B J : Subgroup V) (hJ : J = A ⊓ B)
    (χA : A.comap D.π →* ℂˣ) (χB : B.comap D.π →* ℂˣ)
    (hagree : ∀ a : H, ∀ hA : D.π a ∈ A, ∀ hB : D.π a ∈ B,
      χA ⟨a, hA⟩ = χB ⟨a, hB⟩)
    (r : LiftSection D.π A J) (f : inducedSpace (B.comap D.π) χB)
    (a : A.comap D.π) (g : H) :
    countingAverage D.π A J χA r f ((a : H) * g) =
      (χA a : ℂ) * countingAverage D.π A J χA r f g := by
  classical
  let q := QuotientGroup.mk' (J.subgroupOf A) (preimageProjection D.π A a)
  let e : PolarizationIndex A J ≃ PolarizationIndex A J := Equiv.mulRight q
  unfold countingAverage
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro i
  have he : QuotientGroup.mk' (J.subgroupOf A)
      (preimageProjection D.π A (r.lift i * a)) =
      QuotientGroup.mk' (J.subgroupOf A) (preimageProjection D.π A (r.lift (e i))) := by
    simp only [map_mul, QuotientGroup.coe_mk', r.represents]
    rfl
  have ht := term_congr D A B J hJ χA χB hagree f g he
  simp only [map_mul, Units.val_mul, Subgroup.coe_mul] at ht
  simp only [← mul_assoc]
  rw [mul_assoc (χA a : ℂ), ht]
  have ha : (χA a : ℂ) ≠ 0 := Units.ne_zero _
  have hi : (χA (r.lift i) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

theorem counting_left_covariant {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (T : PolarizationData D)
    (r : LiftSection D.π T.L T.intersection)
    (f : inducedSpace (T.N.comap D.π) T.χN) (a : T.L.comap D.π) (g : H) :
    countingAverage D.π T.L T.intersection T.χL r f ((a : H) * g) =
      (T.χL a : ℂ) * countingAverage D.π T.L T.intersection T.χL r f g := by
  exact average_left_covariant D T.L T.N T.intersection rfl T.χL T.χN
    T.agree_on_intersection r f a g

theorem probability_left_covariant {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (T : PolarizationData D)
    (s : LiftSection D.π T.N T.intersection)
    (h : inducedSpace (T.L.comap D.π) T.χL) (a : T.N.comap D.π) (g : H) :
    probabilityAverage D.π T.N T.intersection T.χN s h ((a : H) * g) =
      (T.χN a : ℂ) * probabilityAverage D.π T.N T.intersection T.χN s h g := by
  change _ * countingAverage D.π T.N T.intersection T.χN s h ((a : H) * g) = _
  rw [average_left_covariant D T.N T.L T.intersection
    (by simp [PolarizationData.intersection, inf_comm]) T.χN T.χL
    (fun a hN hL => (T.agree_on_intersection a hL hN).symm) s h a g]
  unfold probabilityAverage countingAverage
  ring

noncomputable def P {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (T : PolarizationData D)
    (r : LiftSection D.π T.L T.intersection)
    (f : inducedSpace (T.N.comap D.π) T.χN) : inducedSpace (T.L.comap D.π) T.χL :=
  ⟨countingAverage D.π T.L T.intersection T.χL r f,
    counting_left_covariant D T r f⟩

noncomputable def Q {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (T : PolarizationData D)
    (s : LiftSection D.π T.N T.intersection)
    (h : inducedSpace (T.L.comap D.π) T.χL) : inducedSpace (T.N.comap D.π) T.χN :=
  ⟨probabilityAverage D.π T.N T.intersection T.χN s h,
    probability_left_covariant D T s h⟩

private lemma pairing_flip {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (x y : V) : D.pairing x y * D.pairing y x = 1 := by
  have h := D.alternating (x * y)
  simp only [map_mul, MonoidHom.mul_apply, D.alternating, one_mul, mul_one] at h
  simpa only [mul_comm] using h
private lemma maximal_orthogonal {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (A : Subgroup V) (hA : IsMaximalIsotropic D.pairing A)
    (v : V) (hv : ∀ a ∈ A, D.pairing v a = 1) : v ∈ A := by
  let S : Set V := (A : Set V) ∪ {v}
  have hs : ∀ x ∈ S, ∀ y ∈ S, D.pairing x y = 1 := by
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hA.1 x hx y hy
    · have hyv : y = v := hy
      subst y
      have hf := pairing_flip D x v
      rw [hv x hx, mul_one] at hf
      exact hf
    · have hxv : x = v := hx
      subst x
      exact hv y hy
    · have hxv : x = v := hx
      have hyv : y = v := hy
      subst x; subst y
      exact D.alternating v
  have hgen : IsIsotropic D.pairing (Subgroup.closure S) := by
    intro x hx y hy
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      induction hy using Subgroup.closure_induction with
      | mem y hy => exact hs x hx y hy
      | one => simp
      | mul y z hy hz iy iz => simp [iy, iz]
      | inv y hy iy => simp [iy]
    | one => simp
    | mul x z hx hz ix iz => simp [ix, iz]
    | inv x hx ix => simp [ix]
  have hcl := hA.2 (Subgroup.closure S)
    (fun a ha => Subgroup.subset_closure (Or.inl ha)) hgen
  rw [← hcl]
  exact Subgroup.subset_closure (Or.inr rfl)
private lemma character_sum {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂˣ) : (∑ x, (χ x : ℂ)) = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · obtain ⟨x, hx⟩ : ∃ x, (χ x : ℂ) ≠ 1 := by
      by_contra hn
      push Not at hn
      apply h
      ext x
      exact hn x
    have hs : ∑ y, (χ y : ℂ) = (χ x : ℂ) * ∑ y, (χ y : ℂ) := by
      rw [Finset.mul_sum]
      symm
      exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (by intro y; simp [map_mul])
    have hm : ((χ x : ℂ) - 1) * ∑ y, (χ y : ℂ) = 0 := by
      linear_combination -hs
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hx)

open scoped Classical
private lemma restricted_sum {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (A : Subgroup V) (hA : IsMaximalIsotropic D.pairing A)
    (v : V) : (∑ a : A, ((D.pairing v a : ℂˣ) : ℂ)) =
      if v ∈ A then (Fintype.card A : ℂ) else 0 := by
  classical
  let χ : A →* ℂˣ := (rootsOfUnity 3 ℂ).subtype.comp ((D.pairing v).domRestrict A)
  have hc : χ = 1 ↔ v ∈ A := by
    constructor
    · intro hh
      apply maximal_orthogonal D A hA v
      intro a ha
      have he := DFunLike.congr_fun hh (⟨a, ha⟩ : A)
      exact Subtype.ext he
    · intro hv
      ext a
      simpa [χ] using congrArg (fun t : rootsOfUnity 3 ℂ => ((t : ℂˣ) : ℂ)) (hA.1 v hv a a.2)
  change (∑ a : A, (χ a : ℂ)) = _
  rw [character_sum]
  simp only [hc]
open scoped Classical
private lemma full_sum {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (v : V) : (∑ a : V, ((D.pairing v a : ℂˣ) : ℂ)) =
      if v = 1 then (Fintype.card V : ℂ) else 0 := by
  classical
  let χ : V →* ℂˣ := (rootsOfUnity 3 ℂ).subtype.comp (D.pairing v)
  have hc : χ = 1 ↔ v = 1 := by
    constructor
    · intro hh
      apply D.perfect.1
      apply MonoidHom.ext
      intro a
      simpa using (Subtype.ext (DFunLike.congr_fun hh a) : D.pairing v a = 1)
    · rintro rfl
      simp [χ]
  change (∑ a : V, (χ a : ℂ)) = _
  rw [character_sum]
  simp only [hc]
private lemma maximal_card_square {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (A : Subgroup V) (hA : IsMaximalIsotropic D.pairing A) :
    Fintype.card A ^ 2 = Fintype.card V := by
  have hs : (∑ v : V, ∑ a : A, ((D.pairing v a : ℂˣ) : ℂ)) =
      (Fintype.card A : ℂ) ^ 2 := by
    simp_rw [restricted_sum D A hA]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun v : V => v ∈ A).card = Fintype.card A := by
      exact (Fintype.card_subtype _).symm
    rw [hc]
    ring
  have ht : (∑ v : V, ∑ a : A, ((D.pairing v a : ℂˣ) : ℂ)) =
      (Fintype.card V : ℂ) := by
    rw [Finset.sum_comm]
    have hflip : ∀ a : A, (∑ v : V, ((D.pairing v a : ℂˣ) : ℂ)) =
        (∑ v : V, ((D.pairing (a : V) v : ℂˣ) : ℂ)) := by
      intro a
      apply Fintype.sum_equiv (Equiv.inv V)
      intro v
      have hf := pairing_flip D v a
      have he : D.pairing v a = D.pairing (a : V) v⁻¹ := by
        rw [map_inv]
        exact eq_inv_of_mul_eq_one_left hf
      rw [he]
      rfl
    simp_rw [hflip, full_sum]
    have he : ∀ a : A, ((a : V) = 1) ↔ a = 1 := by
      intro a
      change ((a : V) = ((1 : A) : V)) ↔ a = 1
      exact Subtype.val_injective.eq_iff
    simp only [he]
    simp
  have he : (Fintype.card A : ℂ) ^ 2 = (Fintype.card V : ℂ) := hs.symm.trans ht
  exact_mod_cast he
open scoped Classical

theorem exact_quotient_cardinality {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (T : PolarizationData D) :
    Fintype.card (PolarizationIndex T.L T.intersection) =
      Fintype.card (PolarizationIndex T.N T.intersection) ∧
    0 < Fintype.card (PolarizationIndex T.N T.intersection) := by
  have hcard : Fintype.card T.L = Fintype.card T.N := by
    have hL := maximal_card_square D T.L T.maximal_L
    have hN := maximal_card_square D T.N T.maximal_N
    nlinarith
  have hL := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (T.intersection.subgroupOf T.L)
  have hN := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (T.intersection.subgroupOf T.N)
  have heL : Nat.card (T.intersection.subgroupOf T.L) = Nat.card T.intersection :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have heN : Nat.card (T.intersection.subgroupOf T.N) = Nat.card T.intersection :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  rw [heL] at hL
  rw [heN] at hN
  simp only [Nat.card_eq_fintype_card] at hL hN
  refine ⟨?_, Fintype.card_pos⟩
  have hj : 0 < Fintype.card T.intersection := Fintype.card_pos
  nlinarith

private lemma quotient_pairing_sum {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (A J : Subgroup V) (hJA : J ≤ A)
    (hA : IsMaximalIsotropic D.pairing A)
    (r : LiftSection D.π A J) (v : V) (hv : ∀ j ∈ J, D.pairing v j = 1) :
    (∑ i : PolarizationIndex A J, ((D.pairing v (D.π (r.lift i)) : ℂˣ) : ℂ)) =
      if v ∈ A then (Fintype.card (PolarizationIndex A J) : ℂ) else 0 := by
  let φ : A →* ℂˣ := (rootsOfUnity 3 ℂ).subtype.comp ((D.pairing v).domRestrict A)
  have hJ : J.subgroupOf A ≤ φ.ker := by
    intro a ha
    rw [MonoidHom.mem_ker]
    exact congrArg Subtype.val (hv a ha)
  let χ := QuotientGroup.lift (J.subgroupOf A) φ hJ
  have hc : χ = 1 ↔ v ∈ A := by
    constructor
    · intro hh
      apply maximal_orthogonal D A hA v
      intro a ha
      have he := DFunLike.congr_fun hh (QuotientGroup.mk (⟨a, ha⟩ : A))
      exact Subtype.ext he
    · intro hvA
      apply MonoidHom.ext
      intro i
      induction i using QuotientGroup.induction_on with
      | H a =>
        exact congrArg Subtype.val (hA.1 v hvA a a.2)
  have he : ∀ i : PolarizationIndex A J,
      ((D.pairing v (D.π (r.lift i)) : ℂˣ) : ℂ) = (χ i : ℂ) := by
    intro i
    conv_rhs => rw [← r.represents i]
    rfl
  simp_rw [he]
  rw [character_sum]
  simp only [hc]
open scoped Classical commutatorElement
private lemma commute_covariance {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (A : Subgroup V) (χA : A.comap D.π →* ℂˣ)
    (hcentral : ∀ a : A.comap D.π, ∀ ha : (a : H) ∈ D.C,
      χA a = D.ω ⟨(a : H), ha⟩)
    (h : inducedSpace (A.comap D.π) χA) (x : A.comap D.π) (y g : H) :
    (h : H → ℂ) (y * ((x : H) * g)) =
      ((D.pairing (D.π y) (D.π x) : ℂˣ) : ℂ) * (χA x : ℂ) * (h : H → ℂ) (y * g) := by
  let c : H := ⁅y, (x : H)⁆
  have hcC : c ∈ D.C := D.commutator_mem y x
  have hcA : c ∈ A.comap D.π := by
    have hcK : c ∈ D.π.ker := D.quotient_kernel.symm ▸ hcC
    change D.π c ∈ A
    rw [MonoidHom.mem_ker.mp hcK]
    exact A.one_mem
  let ca : A.comap D.π := ⟨c, hcA⟩
  have hca : χA ca = (D.pairing (D.π y) (D.π x) : ℂˣ) := by
    rw [hcentral ca hcC]
    exact D.commutator_pairing y x
  have he : y * ((x : H) * g) = c * ((x : H) * (y * g)) := by
    dsimp [c]
    rw [commutatorElement_def]
    group
  rw [he, h.property ca, h.property x, hca, ← mul_assoc]
open scoped Classical commutatorElement
private lemma lift_mem_iff {H V : Type*} [Group H] [CommGroup V]
    (π : H →* V) (A B : Subgroup V) (r : LiftSection π B (A ⊓ B))
    (i : PolarizationIndex B (A ⊓ B)) : π (r.lift i) ∈ A ↔ i = 1 := by
  have hr := r.represents i
  constructor
  · intro h
    rw [← hr]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨h, (r.lift i).2⟩
  · intro hi
    rw [hi] at hr ⊢
    exact ((QuotientGroup.eq_one_iff _).mp hr).1
open scoped Classical commutatorElement
private lemma counting_composition {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (A B : Subgroup V)
    (hA : IsMaximalIsotropic D.pairing A) (hB : IsMaximalIsotropic D.pairing B)
    (χA : A.comap D.π →* ℂˣ) (χB : B.comap D.π →* ℂˣ)
    (hcentral : ∀ a : A.comap D.π, ∀ ha : (a : H) ∈ D.C,
      χA a = D.ω ⟨(a : H), ha⟩)
    (hagree : ∀ a : H, ∀ hA : D.π a ∈ A, ∀ hB : D.π a ∈ B,
      χA ⟨a, hA⟩ = χB ⟨a, hB⟩)
    (r : LiftSection D.π A (A ⊓ B)) (s : LiftSection D.π B (A ⊓ B))
    (h : inducedSpace (A.comap D.π) χA) (g : H) :
    countingAverage D.π A (A ⊓ B) χA r
      (countingAverage D.π B (A ⊓ B) χB s h) g =
      (Fintype.card (PolarizationIndex A (A ⊓ B)) : ℂ) * (h : H → ℂ) g := by
  unfold countingAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ (j : PolarizationIndex B (A ⊓ B)) (i : PolarizationIndex A (A ⊓ B)),
      (χA (r.lift i) : ℂ)⁻¹ * ((χB (s.lift j) : ℂ)⁻¹ *
        (h : H → ℂ) ((s.lift j : H) * ((r.lift i : H) * g))) =
      ((D.pairing (D.π (s.lift j)) (D.π (r.lift i)) : ℂˣ) : ℂ) *
        ((χB (s.lift j) : ℂ)⁻¹ * (h : H → ℂ) ((s.lift j : H) * g)) := by
    intro j i
    rw [commute_covariance D A χA hcentral h]
    have hn : (χA (r.lift i) : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  simp_rw [hterm, ← Finset.sum_mul]
  have hp : ∀ j : PolarizationIndex B (A ⊓ B),
      ∀ v ∈ A ⊓ B, D.pairing (D.π (s.lift j)) v = 1 := by
    intro j v hv
    exact hB.1 _ (s.lift j).2 v hv.2
  simp_rw [quotient_pairing_sum D A (A ⊓ B) inf_le_left hA r _ (hp _)]
  simp_rw [lift_mem_iff D.π A B s]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hz : D.π (s.lift 1) ∈ A := (lift_mem_iff D.π A B s 1).mpr rfl
  let x : A.comap D.π := ⟨s.lift 1, hz⟩
  have hx : χA x = χB (s.lift 1) := hagree _ hz (s.lift 1).2
  rw [h.property x, hx]
  have hn : (χB (s.lift 1) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

theorem P_Q {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (T : PolarizationData D)
    (r : LiftSection D.π T.L T.intersection)
    (s : LiftSection D.π T.N T.intersection)
    (h : inducedSpace (T.L.comap D.π) T.χL) : P D T r (Q D T s h) = h := by
  apply Subtype.ext
  funext g
  change countingAverage D.π T.L T.intersection T.χL r
    (fun y => (Fintype.card (PolarizationIndex T.N T.intersection) : ℂ)⁻¹ *
      countingAverage D.π T.N T.intersection T.χN s h y) g = (h : H → ℂ) g
  have he : countingAverage D.π T.L T.intersection T.χL r
      (fun y => (Fintype.card (PolarizationIndex T.N T.intersection) : ℂ)⁻¹ *
        countingAverage D.π T.N T.intersection T.χN s h y) g =
      (Fintype.card (PolarizationIndex T.N T.intersection) : ℂ)⁻¹ *
        countingAverage D.π T.L T.intersection T.χL r
          (countingAverage D.π T.N T.intersection T.χN s h) g := by
    unfold countingAverage
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he, counting_composition D T.L T.N T.maximal_L T.maximal_N T.χL T.χN
    T.central_L T.agree_on_intersection r s h g, (exact_quotient_cardinality D T).1]
  have hn : (Fintype.card (PolarizationIndex T.N T.intersection) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem Q_P {H V : Type*} [Group H] [CommGroup V] [Fintype V]
    (D : HeisenbergData H V) (T : PolarizationData D)
    (r : LiftSection D.π T.L T.intersection)
    (s : LiftSection D.π T.N T.intersection)
    (f : inducedSpace (T.N.comap D.π) T.χN) : Q D T s (P D T r f) = f := by
  apply Subtype.ext
  funext g
  change (Fintype.card (PolarizationIndex T.N T.intersection) : ℂ)⁻¹ *
    countingAverage D.π T.N T.intersection T.χN s
      (countingAverage D.π T.L T.intersection T.χL r f) g = (f : H → ℂ) g
  have he : countingAverage D.π T.N T.intersection T.χN s
      (countingAverage D.π T.L T.intersection T.χL r f) g =
      (Fintype.card (PolarizationIndex T.N T.intersection) : ℂ) * (f : H → ℂ) g := by
    have hswap : T.N ⊓ T.L = T.intersection := inf_comm _ _
    generalize hj : T.intersection = J at s r ⊢
    rw [hj] at hswap
    subst J
    exact counting_composition D T.N T.L T.maximal_N T.maximal_L T.χN T.χL
      T.central_N (fun a hN hL => (T.agree_on_intersection a hL hN).symm) s r f g
  rw [he]
  have hn : (Fintype.card (PolarizationIndex T.N T.intersection) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end DedekindZetaZeroFree.FinitePolarization

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Heisenberg.ContinuousMaximalPolarizations
section







namespace DedekindZetaZeroFree.KPLocalPolarization

open DedekindZetaZeroFree.FinitePolarization

def IsMaximalAbelian {H : Type*} [Group H] (A : Subgroup H) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, Commute x y) ∧
    ∀ B : Subgroup H, A ≤ B → (∀ x ∈ B, ∀ y ∈ B, Commute x y) → B = A

theorem exists_maximal_isotropic {D : Type*} [CommGroup D] [Finite D]
    (b : D →* (D →* rootsOfUnity 3 ℂ)) :
    ∃ L : Subgroup D, IsMaximalIsotropic b L := by
  classical
  have hne : {L : Subgroup D | IsIsotropic b L}.Nonempty := by
    refine ⟨⊥, ?_⟩
    intro x hx y hy
    simp only [Subgroup.mem_bot] at hx hy
    subst x; subst y
    simp
  obtain ⟨L, hL, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {L : Subgroup D | IsIsotropic b L}) hne
  exact ⟨L, hL, fun M hLM hM => le_antisymm (hmax hM hLM) hLM⟩

theorem preimage_maximal_abelian {H D : Type*} [Group H] [CommGroup D]
    (π : H →* D) (hπ : Function.Surjective π)
    (b : D →* (D →* rootsOfUnity 3 ℂ))
    (hcommute : ∀ x y : H, Commute x y ↔ b (π x) (π y) = 1)
    (L : Subgroup D) (hL : IsMaximalIsotropic b L) :
    IsMaximalAbelian (L.comap π) := by
  refine ⟨fun x hx y hy => (hcommute x y).2 (hL.1 (π x) hx (π y) hy), ?_⟩
  intro B hLB hB
  have hBL : B.map π = L := by
    apply hL.2
    · intro d hd
      obtain ⟨x, rfl⟩ := hπ d
      exact Subgroup.mem_map.mpr ⟨x, hLB hd, rfl⟩
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hy
      exact (hcommute u v).1 (hB u hu v hv)
  apply le_antisymm _ hLB
  intro x hx
  show π x ∈ L
  rw [← hBL]
  exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

theorem continuous_character_extension {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H]
    (C A : Subgroup H) (hCA : C ≤ A) (hCopen : IsOpen (C : Set H))
    (hAabelian : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (ω : C →ₜ* ℂˣ) :
    ∃ ωA : A →ₜ* ℂˣ, ∀ a : A, ∀ ha : (a : H) ∈ C,
      ωA a = ω ⟨(a : H), ha⟩ := by
  classical
  letI : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun x y => Subtype.ext (hAabelian x x.2 y y.2).eq }
  letI : CommGroup C :=
    { (inferInstance : Group C) with
      mul_comm := fun x y => Subtype.ext (hAabelian x (hCA x.2) y (hCA y.2)).eq }
  letI : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow (Nat.pos_of_ne_zero hn).ne'] at hz
      exact a.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    change Additive.ofMul ((Units.mk0 z hz0) ^ n) = a
    apply congrArg Additive.ofMul
    apply Units.ext
    exact hz)
  letI : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let i : C →* A := Subgroup.inclusion hCA
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun a : A => (a : H)) h
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    i.toAdditive hi ω.toMonoidHom.toAdditive
  let fM : A →* ℂˣ :=
    { toFun := fun a => (f (Additive.ofMul a)).toMul
      map_one' := f.map_zero
      map_mul' := f.map_add }
  have hext : ∀ c : C, fM (i c) = ω c := by
    intro c
    exact congrArg Additive.toMul (DFunLike.congr_fun hf (Additive.ofMul c))
  have hfcont : Continuous fM := by
    apply continuous_of_continuousAt_one fM
    have hiind : Topology.IsInducing i := (Topology.IsEmbedding.inclusion hCA).isInducing
    have hirange : Set.range i = {a : A | (a : H) ∈ C} := by
      ext a
      constructor
      · rintro ⟨c, rfl⟩
        exact c.2
      · intro ha
        exact ⟨⟨a, ha⟩, rfl⟩
    have hmem : Set.range i ∈ nhds (i (1 : C)) := by
      rw [hirange]
      exact (hCopen.preimage continuous_subtype_val).mem_nhds C.one_mem
    have hc : Continuous (fM ∘ i) := by
      have heq : fM ∘ i = ω := funext hext
      rw [heq]
      exact ω.continuous
    have hcat := (hiind.continuousAt_iff' hmem).mp (hc.continuousAt (x := (1 : C)))
    simpa only [map_one] using hcat
  refine ⟨⟨fM, hfcont⟩, ?_⟩
  intro a ha
  exact hext ⟨(a : H), ha⟩

theorem exists_continuous_maximal_polarization {H D : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup D] [Finite D]
    (π : H →* D) (hπ : Function.Surjective π)
    (C : Subgroup H) (hC : π.ker = C) (hCopen : IsOpen (C : Set H))
    (b : D →* (D →* rootsOfUnity 3 ℂ))
    (hcommute : ∀ x y : H, Commute x y ↔ b (π x) (π y) = 1)
    (ω : C →ₜ* ℂˣ) :
    ∃ L : Subgroup D, IsMaximalIsotropic b L ∧
      IsMaximalAbelian (L.comap π) ∧
      ∃ ωL : L.comap π →ₜ* ℂˣ,
        ∀ a : L.comap π, ∀ ha : (a : H) ∈ C, ωL a = ω ⟨(a : H), ha⟩ := by
  obtain ⟨L, hL⟩ := exists_maximal_isotropic b
  have hA := preimage_maximal_abelian π hπ b hcommute L hL
  refine ⟨L, hL, hA, ?_⟩
  apply continuous_character_extension C (L.comap π) _ hCopen hA.1 ω
  intro x hx
  show π x ∈ L
  have hxker : x ∈ π.ker := by rw [hC]; exact hx
  rw [MonoidHom.mem_ker] at hxker
  rw [hxker]
  exact L.one_mem

end DedekindZetaZeroFree.KPLocalPolarization

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Heisenberg.LocalStoneVonNeumann
section







section

namespace DedekindZetaZeroFree.KPLocalHeisenbergPolarization

open DedekindZetaZeroFree.FinitePolarization

theorem maximal_isotropic_index {D : Type*} [CommGroup D] [Finite D]
    (b : D →* (D →* rootsOfUnity 3 ℂ))
    (halt : ∀ d : D, b d d = 1) (hperfect : Function.Bijective b)
    (L : Subgroup D) (hL : IsMaximalIsotropic b L) :
    L.index = Nat.sqrt (Nat.card D) := by
  classical
  have hexp : ∀ x : D, x ^ 3 = 1 := by
    intro x
    apply hperfect.1
    apply MonoidHom.ext
    intro y
    change b (x ^ 3) y = b 1 y
    simp only [map_pow, map_one, MonoidHom.pow_apply, MonoidHom.one_apply]
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp (b x y).property
  let p : D →* (D →* ℂˣ) := (MonoidHom.compHom (rootsOfUnity 3 ℂ).subtype).comp b
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      apply hperfect.1
      apply MonoidHom.ext
      intro z
      apply Subtype.ext
      exact congrArg (fun f : D →* ℂˣ => f z) h
    · intro f
      let f' : D →* rootsOfUnity 3 ℂ := f.codRestrict _ (fun x => by
        rw [mem_rootsOfUnity, ← map_pow, hexp, map_one])
      obtain ⟨x, hx⟩ := hperfect.2 f'
      refine ⟨x, ?_⟩
      apply MonoidHom.ext
      intro z
      exact congrArg (fun g : D →* rootsOfUnity 3 ℂ => (g z : ℂˣ)) hx
  have horth := orthogonal_eq_of_isMaximalIsotropic b halt hL
  let k := (MonoidHom.domRestrictHom L ℂˣ).ker
  have hmem : ∀ x : D, p x ∈ k ↔ x ∈ L := by
    intro x
    change (MonoidHom.domRestrictHom L ℂˣ) (p x) = 1 ↔ x ∈ L
    have hr : x ∈ L ↔ ∀ l : L, b (l : D) x = 1 := by
      rw [← mem_orthogonal, horth]
    rw [hr]
    constructor
    · intro hx l
      have h := congrArg (fun f : L →* ℂˣ => f l) hx
      have h' : b x l = 1 := Subtype.ext h
      rw [pairing_swap_inv b halt, h', inv_one]
    · intro hx
      apply MonoidHom.ext
      intro l
      change (b x l : ℂˣ) = 1
      rw [pairing_swap_inv b halt, hx, inv_one]
      rfl
  let f : L → k := fun x => ⟨p x, (hmem x).mpr x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hp.1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := hp.2 y
      have hxL : x ∈ L := (hmem x).mp (hx ▸ y.property)
      exact ⟨⟨x, hxL⟩, Subtype.ext hx⟩
  have hc : Nat.card L = L.index := by
    rw [Nat.card_congr (Equiv.ofBijective f hf)]
    exact (CommGroup.card_domRestrictHom_ker ℂ L).trans L.index_eq_card.symm
  rw [← L.card_mul_index, hc, Nat.sqrt_eq]

end DedekindZetaZeroFree.KPLocalHeisenbergPolarization

end

section

namespace DedekindZetaZeroFree.KPLocalHeisenbergPolarization

theorem finite_of_scalar_finite_index {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (hρ : ρ.IsIrreducible) (C : Subgroup H) [C.FiniteIndex]
    (ω : C →* ℂˣ) (hscalar : ∀ (c : C) (v : V),
      ρ (c : H) v = (ω c : ℂ) • v) : Module.Finite ℂ V := by
  classical
  letI : ρ.IsIrreducible := hρ
  nontriviality V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ (Set.range fun g : H => ρ g v)
      apply_mem_toSubmodule := by
        intro g x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨k, rfl⟩ := hx
          apply Submodule.subset_span
          exact ⟨g * k, by simp [map_mul]⟩
        | zero => simpa using (Submodule.zero_mem (Submodule.span ℂ
            (Set.range fun k : H => ρ k v)))
        | add x y hx hy ihx ihy =>
          simpa using Submodule.add_mem _ ihx ihy
        | smul a x hx ih =>
          simpa using Submodule.smul_mem _ a ih }
  have hvW : v ∈ W := by
    change v ∈ Submodule.span ℂ (Set.range fun g : H => ρ g v)
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left (by
    intro h
    have : v = 0 := by
      have hmem : v ∈ (⊥ : Subrepresentation ρ) := h ▸ hvW
      exact (show v ∈ (⊥ : Submodule ℂ V) from hmem)
    exact hv this)
  let f : H ⧸ C → V := fun q => ρ q.out v
  have horbit : ∀ g : H, ρ g v ∈ Submodule.span ℂ (Set.range f) := by
    intro g
    let q : H ⧸ C := QuotientGroup.mk g
    have hc : q.out⁻¹ * g ∈ C := QuotientGroup.eq.mp (Quotient.out_eq' q)
    let c : C := ⟨q.out⁻¹ * g, hc⟩
    have hg : g = q.out * (c : H) := by simp [c]
    rw [hg, map_mul]
    change ρ q.out (ρ (c : H) v) ∈ Submodule.span ℂ (Set.range f)
    rw [hscalar, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have hspan : Submodule.span ℂ (Set.range f) = ⊤ := by
    apply top_unique
    have hwtop : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hW
    rw [← hwtop]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr horbit)
  exact ⟨⟨(Set.finite_range f).toFinset, by
    simpa using hspan⟩⟩

end DedekindZetaZeroFree.KPLocalHeisenbergPolarization

end

section

namespace DedekindZetaZeroFree.KPLocalHeisenbergPolarization

open scoped commutatorElement
open DedekindZetaZeroFree.FinitePolarization

private theorem trace_off_center {H D V : Type*}
    [Group H] [CommGroup D] [Finite D] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V]
    (C : Subgroup H) (π : H →* D) (hπ : Function.Surjective π)
    (ω : C →* ℂˣ) (b : D →* (D →* rootsOfUnity 3 ℂ))
    (halt : ∀ d : D, b d d = 1) (hperfect : Function.Bijective b)
    (hcomm : ∀ x y : H, ⁅x, y⁆ ∈ C)
    (hpair : ∀ x y : H, ω ⟨⁅x, y⁆, hcomm x y⟩ = (b (π x) (π y) : ℂˣ))
    (ρ : Representation ℂ H V)
    (hscalar : ∀ (c : C) (v : V), ρ (c : H) v = (ω c : ℂ) • v)
    (a : H) (ha : π a ≠ 1) : LinearMap.trace ℂ V (ρ a) = 0 := by
  have hex : ∃ d : D, b d (π a) ≠ 1 := by
    by_contra hh
    push Not at hh
    apply ha
    apply hperfect.1
    apply MonoidHom.ext
    intro d
    rw [map_one, MonoidHom.one_apply, pairing_swap_inv b halt, hh, inv_one]
  obtain ⟨d, hd⟩ := hex
  obtain ⟨g, hg⟩ := hπ d
  let z : ℂ := ((b d (π a) : ℂˣ) : ℂ)
  have hz : z ≠ 1 := by
    intro h
    apply hd
    apply Subtype.ext
    apply Units.ext
    exact h
  have hconj : ρ g * ρ a * ρ g⁻¹ = z • ρ a := by
    have hc : ρ ⁅g, a⁆ = z • (1 : Module.End ℂ V) := by
      ext v
      rw [hscalar ⟨⁅g, a⁆, hcomm g a⟩ v, hpair, hg]
      rfl
    calc
      ρ g * ρ a * ρ g⁻¹ = ρ (⁅g, a⁆ * a) := by
        rw [← map_mul, ← map_mul]
        congr 1
        rw [commutatorElement_def]
        group
      _ = z • ρ a := by rw [map_mul, hc, smul_mul_assoc, one_mul]
  have ht : LinearMap.trace ℂ V (ρ a) = z * LinearMap.trace ℂ V (ρ a) := by
    calc
      _ = LinearMap.trace ℂ V (ρ g * ρ a * ρ g⁻¹) := by
        symm
        simpa only [← map_inv, Representation.asGroupHom_apply] using
          LinearMap.trace_conj ℂ (ρ a) (ρ.asGroupHom g)
      _ = _ := by rw [hconj, map_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by linear_combination -ht :
    (z - 1) * LinearMap.trace ℂ V (ρ a) = 0)).resolve_left (sub_ne_zero.mpr hz)

private theorem finite_average_functional {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]
    (τ : Representation ℂ G V)
    (ht : ∀ g : G, g ≠ 1 → LinearMap.trace ℂ V (τ g) = 0) :
    ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ (g : G) (v : V), ℓ (τ g v) = ℓ v := by
  classical
  letI := Fintype.ofFinite G
  let P : Module.End ℂ V := ∑ g : G, τ g
  have htr : LinearMap.trace ℂ V P = (Module.finrank ℂ V : ℂ) := by
    dsimp [P]
    rw [map_sum]
    rw [Finset.sum_eq_single 1]
    · rw [map_one, LinearMap.trace_one]
    · intro g _ hg
      exact ht g hg
    · simp
  have hP : P ≠ 0 := by
    intro hh
    rw [hh, map_zero] at htr
    exact (Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := ℂ) (M := V)))) htr.symm
  have hinv (g : G) : P * τ g = P := by
    dsimp [P]
    rw [Finset.sum_mul]
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  obtain ⟨v, hv⟩ : ∃ v : V, P v ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hP (LinearMap.ext hh)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  refine ⟨f.comp P, ?_, ?_⟩
  · intro hh
    exact hf (LinearMap.congr_fun hh v)
  · intro g v
    change f ((P * τ g) v) = f (P v)
    rw [hinv]

theorem exists_polarization_eigenfunctional {H D V : Type*}
    [Group H] [CommGroup D] [Finite D] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V]
    (C : Subgroup H) (hC : C ≤ Subgroup.center H)
    (π : H →* D) (hπ : Function.Surjective π) (hker : π.ker = C)
    (ω : C →* ℂˣ) (b : D →* (D →* rootsOfUnity 3 ℂ))
    (halt : ∀ d : D, b d d = 1) (hperfect : Function.Bijective b)
    (hcomm : ∀ x y : H, ⁅x, y⁆ ∈ C)
    (hpair : ∀ x y : H, ω ⟨⁅x, y⁆, hcomm x y⟩ = (b (π x) (π y) : ℂˣ))
    (L : Subgroup D) (hL : IsMaximalIsotropic b L)
    (χ : L.comap π →* ℂˣ)
    (hext : ∀ a : L.comap π, ∀ ha : (a : H) ∈ C,
      χ a = ω ⟨(a : H), ha⟩)
    (ρ : Representation ℂ H V) (hρ : ρ.IsIrreducible)
    (hscalar : ∀ (c : C) (v : V), ρ (c : H) v = (ω c : ℂ) • v) :
    ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧
      ∀ (a : L.comap π) (v : V), ℓ (ρ (a : H) v) = (χ a : ℂ) * ℓ v := by
  classical
  haveI : ρ.IsIrreducible := hρ
  haveI : Nontrivial V := by
    by_contra hn
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    have hh : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply Subrepresentation.ext
      ext v
      simp [Subsingleton.elim v 0]
    exact bot_ne_top hh
  let A := L.comap π
  let f : A →* L := π.subgroupComap L
  have hf : Function.Surjective f := π.subgroupComap_surjective_of_surjective L hπ
  let σ : Representation ℂ A V :=
    { toFun := fun a => ((χ a : ℂ)⁻¹) • ρ (a : H)
      map_one' := by simp
      map_mul' := by
        intro a a'
        simp only [map_mul, Subgroup.coe_mul, Units.val_mul, mul_inv_rev]
        rw [smul_mul_smul_comm, mul_comm] }
  have hk : f.ker ≤ σ.asGroupHom.ker := by
    intro a ha
    have haC : (a : H) ∈ C := by
      rw [← hker]
      apply MonoidHom.mem_ker.mpr
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change ((χ a : ℂ)⁻¹) • ρ (a : H) = 1
    ext v
    change ((χ a : ℂ)⁻¹) • ρ (a : H) v = v
    rw [hscalar ⟨a, haC⟩ v, ← hext a haC, smul_smul, inv_mul_cancel₀ (Units.ne_zero _)]
    simp
  let t : L →* (Module.End ℂ V)ˣ := f.liftOfSurjective hf ⟨σ.asGroupHom, hk⟩
  let τ : Representation ℂ L V := (Units.coeHom _).comp t
  have he (a : A) : τ (f a) = σ a := by
    have h := f.liftOfRightInverse_comp_apply (Function.surjInv hf)
      (Function.rightInverse_surjInv hf) ⟨σ.asGroupHom, hk⟩ a
    exact congrArg Units.val h
  have ht (l : L) (hl : l ≠ 1) : LinearMap.trace ℂ V (τ l) = 0 := by
    obtain ⟨a, rfl⟩ := hf l
    rw [he]
    change LinearMap.trace ℂ V (((χ a : ℂ)⁻¹) • ρ (a : H)) = 0
    rw [map_smul, trace_off_center C π hπ ω b halt hperfect hcomm hpair ρ hscalar]
    · simp
    · intro ha
      apply hl
      exact Subtype.ext ha
  obtain ⟨ℓ, hℓ, hinv⟩ := finite_average_functional τ ht
  refine ⟨ℓ, hℓ, ?_⟩
  intro a v
  have hh := hinv (f a) v
  rw [he] at hh
  change ℓ (((χ a : ℂ)⁻¹) • ρ (a : H) v) = ℓ v at hh
  rw [map_smul, smul_eq_mul] at hh
  calc
    ℓ (ρ (a : H) v) = (χ a : ℂ) * ((χ a : ℂ)⁻¹ * ℓ (ρ (a : H) v)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
    _ = _ := by rw [hh]

end DedekindZetaZeroFree.KPLocalHeisenbergPolarization

end

section

namespace DedekindZetaZeroFree.KPLocalHeisenbergPolarization

open DedekindZetaZeroFree.FinitePolarization

theorem coefficient_intertwiner {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V]
    (A : Subgroup H) (χ : A →* ℂˣ)
    (ρ : Representation ℂ H V)
    (σ : Representation ℂ H (inducedSpace A χ))
    (htranslate : ∀ (g : H) (f : inducedSpace A χ) (x : H),
      (σ g f).val x = f.val (x * g))
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0)
    (hcov : ∀ (a : A) (v : V), ℓ (ρ (a : H) v) = (χ a : ℂ) * ℓ v) :
    ∃ F : Representation.IntertwiningMap ρ σ, F ≠ 0 ∧
      ∀ (v : V) (g : H), (F v).val g = ℓ (ρ g v) := by
  classical

  have hmem : ∀ v : V, (fun g : H => ℓ (ρ g v)) ∈ inducedSpace A χ := by
    intro v a g
    show ℓ (ρ ((a : H) * g) v) = (χ a : ℂ) * ℓ (ρ g v)
    rw [map_mul, Module.End.mul_apply, hcov a (ρ g v)]

  let φ : V →ₗ[ℂ] inducedSpace A χ :=
    { toFun := fun v => ⟨fun g => ℓ (ρ g v), hmem v⟩
      map_add' := fun v w => by
        apply Subtype.ext
        funext g
        simp
      map_smul' := fun c v => by
        apply Subtype.ext
        funext g
        simp [smul_eq_mul] }
  have hφval : ∀ (v : V) (g : H), (φ v).val g = ℓ (ρ g v) := fun v g => rfl

  have hφ : ∀ (g : H) (v : V), φ (ρ g v) = σ g (φ v) := by
    intro g v
    apply Subtype.ext
    funext x
    rw [htranslate g (φ v) x, hφval, hφval]
    show ℓ (ρ x (ρ g v)) = ℓ (ρ (x * g) v)
    rw [show ρ (x * g) v = ρ x (ρ g v) from by rw [map_mul, Module.End.mul_apply]]
  let F : Representation.IntertwiningMap ρ σ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ σ φ hφ
  have hFval : ∀ (v : V) (g : H), (F v).val g = ℓ (ρ g v) := by
    intro v g
    exact hφval v g
  refine ⟨F, ?_, hFval⟩

  intro hzero
  obtain ⟨v, hv⟩ : ∃ v : V, ℓ v ≠ 0 :=
    not_forall.mp (fun hall => hℓ (LinearMap.ext hall))
  have h1 : (F v).val 1 = ℓ v := by
    rw [hFval v 1, map_one, Module.End.one_apply]
  have h2 : (F v).val 1 = 0 := by
    rw [hzero]
    rfl
  exact hv (by rw [← h1, h2])

end DedekindZetaZeroFree.KPLocalHeisenbergPolarization

end

section

namespace DedekindZetaZeroFree.KPLocalStoneVonNeumann

open scoped commutatorElement Valued
open ValuativeRel
open DedekindZetaZeroFree.FinitePolarization

structure LocalHeisenbergData (H D : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D] where
  C : Subgroup H
  central : C ≤ Subgroup.center H
  center_open : IsOpen (C : Set H)
  π : H →* D
  quotient_surjective : Function.Surjective π
  quotient_kernel : π.ker = C
  ω : C →ₜ* ℂˣ
  character_kernel_open : IsOpen {c : C | ω c = 1}
  pairing : D →* (D →* rootsOfUnity 3 ℂ)
  alternating : ∀ d : D, pairing d d = 1
  perfect : Function.Bijective pairing
  commutator_mem : ∀ x y : H, ⁅x, y⁆ ∈ C
  commutator_pairing : ∀ x y : H,
    ω ⟨⁅x, y⁆, commutator_mem x y⟩ = (pairing (π x) (π y) : ℂˣ)
  detects_commutation : ∀ x y : H, Commute x y ↔ pairing (π x) (π y) = 1

structure Polarization {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D] (T : LocalHeisenbergData H D) where
  L : Subgroup D
  maximal : IsMaximalIsotropic T.pairing L
  ωL : L.comap T.π →ₜ* ℂˣ
  extends_center : ∀ a : L.comap T.π, ∀ ha : (a : H) ∈ T.C,
    ωL a = T.ω ⟨(a : H), ha⟩

theorem inducedSpace_stable {H : Type*} [Group H] [TopologicalSpace H]
    (A : Subgroup H) (χ : A →* ℂˣ) (g : H) :
    inducedSpace A χ ≤ Submodule.comap
      (rightTranslationRepresentation (G := H) g) (inducedSpace A χ) := by
  intro f hf a x
  change f (((a : H) * x) * g) = (χ a : ℂ) * f (x * g)
  rw [mul_assoc, hf a (x * g)]

def inducedRepresentation {H : Type*} [Group H] [TopologicalSpace H]
    (A : Subgroup H) (χ : A →* ℂˣ) :
    Representation ℂ H (inducedSpace A χ) :=
  (rightTranslationRepresentation (G := H)).subrepresentation
    (inducedSpace A χ) (inducedSpace_stable A χ)

abbrev InducedModule {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    {T : LocalHeisenbergData H D} (P : Polarization T) :=
  inducedSpace (P.L.comap T.π) P.ωL.toMonoidHom

def tau {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    {T : LocalHeisenbergData H D} (P : Polarization T) :
    Representation ℂ H (InducedModule P) :=
  inducedRepresentation (P.L.comap T.π) P.ωL.toMonoidHom

def HasCentralCharacter {H V : Type*} [Group H] [AddCommGroup V] [Module ℂ V]
    (C : Subgroup H) (ω : C →* ℂˣ) (ρ : Representation ℂ H V) : Prop :=
  ∀ (c : C) (v : V), ρ (c : H) v = (ω c : ℂ) • v

theorem tau_hasCentralCharacter {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) :
    HasCentralCharacter T.C T.ω.toMonoidHom (tau P) := by
  intro c f
  have hc : T.π (c : H) = 1 := by
    have hker : (c : H) ∈ T.π.ker := by rw [T.quotient_kernel]; exact c.property
    exact hker
  let a : P.L.comap T.π := ⟨c, by change T.π (c : H) ∈ P.L; rw [hc]; exact P.L.one_mem⟩
  apply Subtype.ext
  funext x
  change f.val (x * (c : H)) = (T.ω c : ℂ) * f.val x
  rw [Subgroup.mem_center_iff.mp (T.central c.property) x, f.property a x]
  change (P.ωL a : ℂ) * f.val x = (T.ω c : ℂ) * f.val x
  rw [P.extends_center a c.property]

theorem tau_smooth {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) : SmoothRepresentation (tau P) := by
  let J : Subgroup H := T.ω.toMonoidHom.ker.map T.C.subtype
  have hJ : IsOpen (J : Set H) :=
    T.center_open.isOpenMap_subtype_val _ T.character_kernel_open
  intro v
  refine ⟨⟨J, hJ⟩, ?_⟩
  intro j hj
  obtain ⟨c, hc, rfl⟩ := hj
  change tau P (c : H) v = v
  rw [tau_hasCentralCharacter T P c v]
  change T.ω.toMonoidHom c = 1 at hc
  change (T.ω c : ℂ) • v = v
  rw [show T.ω c = 1 from hc]
  simp

theorem tau_moduleFinite {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) : Module.Finite ℂ (InducedModule P) := by
  classical
  let r : D → H := Function.surjInv T.quotient_surjective
  have hr : ∀ d, T.π (r d) = d := Function.surjInv_eq T.quotient_surjective
  let ev : InducedModule P →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun f d => f.val (r d)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Module.Finite.of_injective ev
  intro f g hfg
  apply Subtype.ext
  funext x
  let y := r (T.π x)
  have ha : x * y⁻¹ ∈ P.L.comap T.π := by
    change T.π (x * y⁻¹) ∈ P.L
    rw [map_mul, map_inv, hr]
    simp
  let a : P.L.comap T.π := ⟨x * y⁻¹, ha⟩
  have hxy : (a : H) * y = x := by dsimp [a]; simp
  rw [← hxy, f.property a y, g.property a y]
  congr 1
  exact congrFun hfg (T.π x)

 noncomputable def inducedCosetEquiv {H : Type*} [Group H]
    (A : Subgroup H) [A.Normal] (χ : A →* ℂˣ) : inducedSpace A χ ≃ₗ[ℂ] (H ⧸ A → ℂ) := by
  classical
  let q : H →* H ⧸ A := QuotientGroup.mk' A
  let r := Function.surjInv (QuotientGroup.mk'_surjective A)
  have hr : ∀ d, q (r d) = d := Function.surjInv_eq (QuotientGroup.mk'_surjective A)
  let a (x : H) : A := ⟨x * (r (q x))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (x * (r (q x))⁻¹) = 1
    rw [map_mul, map_inv, hr, mul_inv_cancel]⟩
  have ha (b : A) (x : H) : a ((b : H) * x) = b * a x := by
    apply Subtype.ext
    have hb : q (b : H) = 1 := (QuotientGroup.eq_one_iff _).mpr b.property
    simp [a, map_mul, hb, mul_assoc]
  have har (d : H ⧸ A) : a (r d) = 1 := by
    apply Subtype.ext
    simp [a, hr]
  refine
    { toFun := fun f d => f.val (r d)
      invFun := fun f => ⟨fun x => (χ (a x) : ℂ) * f (q x), ?_⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := ?_
      right_inv := ?_ }
  · intro b x
    have hb : q (b : H) = 1 := (QuotientGroup.eq_one_iff _).mpr b.property
    simp [ha, map_mul, hb, mul_assoc]
  · intro f
    apply Subtype.ext
    funext x
    have hax : (a x : H) * r (q x) = x := by dsimp [a]; simp
    exact (f.property (a x) (r (q x))).symm.trans (by rw [hax])
  · intro f
    funext d
    simp [har, hr]

theorem tau_finrank_eq_index {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) :
    Module.finrank ℂ (InducedModule P) = (P.L.comap T.π).index := by
  classical
  let A := P.L.comap T.π
  letI : A.Normal := inferInstance
  letI : A.FiniteIndex := inferInstance
  letI : Fintype (H ⧸ A) := Fintype.ofFinite _
  rw [(inducedCosetEquiv A P.ωL.toMonoidHom).finrank_eq, Module.finrank_pi]
  exact (Nat.card_eq_fintype_card).symm

theorem diagonal_isolation {ι k : Type*} [Finite ι] [DecidableEq ι] [Field k]
    (S : Submodule k (ι → k))
    (hsep : ∀ i j : ι, i ≠ j → ∃ m : ι → k,
      m i ≠ m j ∧ ∀ f ∈ S, (fun a => m a * f a) ∈ S)
    (f : ι → k) (hf : f ∈ S) (i : ι) : Pi.single i (f i) ∈ S := by
  classical
  letI := Fintype.ofFinite ι
  have aux : ∀ s : Finset ι, ∃ g ∈ S, g i = f i ∧ ∀ j ∈ s, j ≠ i → g j = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hf, rfl, by simp⟩
    | @insert j s hjs ih =>
      obtain ⟨g, hg, hgi, hgz⟩ := ih
      by_cases hji : j = i
      · exact ⟨g, hg, hgi, by simpa [hji] using hgz⟩
      obtain ⟨m, hm, hSm⟩ := hsep i j (Ne.symm hji)
      let g' : ι → k := (m i - m j)⁻¹ • ((fun a => m a * g a) - m j • g)
      refine ⟨g', S.smul_mem _ (S.sub_mem (hSm g hg) (S.smul_mem _ hg)), ?_, ?_⟩
      · change (m i - m j)⁻¹ * (m i * g i - m j * g i) = f i
        rw [← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr hm), hgi]
      · intro a ha hai
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simp [g']
        · simp [g', hgz a ha hai]
  obtain ⟨g, hg, hgi, hgz⟩ := aux Finset.univ
  have he : g = Pi.single i (f i) := by
    funext j
    by_cases hji : j = i
    · subst j; simpa using hgi
    · simp [Pi.single_apply, hji, hgz j (Finset.mem_univ _) hji]
  exact he ▸ hg

theorem tau_diagonal_formula {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T)
    (a : P.L.comap T.π) (f : InducedModule P) (x : H) :
    (tau P (a : H) f).val x =
      (T.pairing (T.π x) (T.π a) : ℂˣ) * (P.ωL a : ℂ) * f.val x := by
  let c : T.C := ⟨⁅x, (a : H)⁆, T.commutator_mem x a⟩
  have hc : (c : H) ∈ P.L.comap T.π := by
    change T.π (c : H) ∈ P.L
    have hker : (c : H) ∈ T.π.ker := by rw [T.quotient_kernel]; exact c.property
    rw [show T.π (c : H) = 1 from hker]
    exact P.L.one_mem
  let b : P.L.comap T.π := ⟨c, hc⟩
  have hmul : x * (a : H) = (b : H) * ((a : H) * x) := by
    simp [b, c, commutatorElement_def, mul_assoc]
  change f.val (x * (a : H)) = _
  rw [hmul, f.property b, f.property a, ← mul_assoc]
  congr 2
  have hω := P.extends_center b c.property
  change (P.ωL b : ℂ) = _
  rw [hω]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) (T.commutator_pairing x a)

theorem polarization_separates {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) (x y : H)
    (hxy : (x : H ⧸ P.L.comap T.π) ≠ y) :
    ∃ a : P.L.comap T.π,
      (T.pairing (T.π x) (T.π a) : ℂˣ) ≠ (T.pairing (T.π y) (T.π a) : ℂˣ) := by
  classical
  by_contra! h
  apply hxy
  apply QuotientGroup.eq_iff_div_mem.mpr
  change T.π (x / y) ∈ P.L
  rw [← orthogonal_eq_of_isMaximalIsotropic T.pairing T.alternating P.maximal,
    mem_orthogonal]
  intro l
  obtain ⟨a, ha⟩ := T.quotient_surjective l
  have haL : a ∈ P.L.comap T.π := by change T.π a ∈ P.L; rw [ha]; exact l.property
  have hh := h ⟨a, haL⟩
  have hh' : T.pairing (T.π x) (T.π a) = T.pairing (T.π y) (T.π a) :=
    Subtype.ext hh
  have hh'' : T.pairing (T.π a) (T.π x) = T.pairing (T.π a) (T.π y) := by
    rw [pairing_swap_inv T.pairing T.alternating (T.π x) (T.π a),
      pairing_swap_inv T.pairing T.alternating (T.π y) (T.π a), hh']
  change T.pairing (l : D) (T.π (x / y)) = 1
  rw [← ha, map_div, map_div, hh'']
  simp

theorem tau_irreducible {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) : (tau P).IsIrreducible := by
  classical
  let A := P.L.comap T.π
  letI : A.Normal := inferInstance
  letI : A.FiniteIndex := inferInstance
  letI : Fintype (H ⧸ A) := Fintype.ofFinite _
  let q : H →* H ⧸ A := QuotientGroup.mk' A
  let r := Function.surjInv (QuotientGroup.mk'_surjective A)
  have hr : ∀ d, q (r d) = d := Function.surjInv_eq (QuotientGroup.mk'_surjective A)
  let e := inducedCosetEquiv A P.ωL.toMonoidHom
  have he (f : InducedModule P) (d : H ⧸ A) : e f d = f.val (r d) := rfl
  have hn : Nontrivial (InducedModule P) := e.toEquiv.nontrivial
  letI := hn
  have hbt : (⊥ : Subrepresentation (tau P)) ≠ ⊤ := by
    intro h
    have hall : ∀ f : InducedModule P, f = 0 := by
      intro f
      have hf : f ∈ (⊥ : Subrepresentation (tau P)) := h ▸ (show f ∈ (⊤ : Subrepresentation (tau P)) from trivial)
      change f ∈ (⊥ : Submodule ℂ (InducedModule P)) at hf
      simpa using hf
    obtain ⟨f, hf⟩ := exists_ne (0 : InducedModule P)
    exact hf (hall f)
  letI : Nontrivial (Subrepresentation (tau P)) := ⟨⟨⊥, ⊤, hbt⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro S hS
  let F := S.toSubmodule.map e.toLinearMap
  have hstable : ∀ a : A, ∀ f ∈ F,
      (fun d => ((T.pairing (T.π (r d)) (T.π a) : ℂˣ) : ℂ) *
        (P.ωL a : ℂ) * f d) ∈ F := by
    intro a f hf
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hf
    refine Submodule.mem_map.mpr ⟨tau P (a : H) v, S.apply_mem_toSubmodule a hv, ?_⟩
    funext d
    exact tau_diagonal_formula T P a v (r d)
  have hsep : ∀ i j : H ⧸ A, i ≠ j → ∃ m : H ⧸ A → ℂ,
      m i ≠ m j ∧ ∀ f ∈ F, (fun d => m d * f d) ∈ F := by
    intro i j hij
    have hrij : (r i : H ⧸ A) ≠ r j := by
      intro heq
      apply hij
      calc i = q (r i) := (hr i).symm
        _ = q (r j) := heq
        _ = j := hr j
    obtain ⟨a, ha⟩ := polarization_separates T P (r i) (r j) hrij
    refine ⟨fun d => ((T.pairing (T.π (r d)) (T.π a) : ℂˣ) : ℂ) * (P.ωL a : ℂ), ?_, ?_⟩
    · intro h
      apply ha
      apply Units.ext
      exact (mul_right_cancel₀ (Units.ne_zero (P.ωL a)) h)
    · intro f hf
      simpa [mul_assoc] using hstable a f hf
  have hF : F ≠ ⊥ := by
    intro h
    apply hS
    ext v
    change v ∈ S.toSubmodule ↔ v = 0
    constructor
    · intro hv
      apply e.injective
      have hv' : e v ∈ F := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
      simpa [h] using hv'
    · rintro rfl; exact S.toSubmodule.zero_mem
  obtain ⟨f, hf, hf0⟩ := F.ne_bot_iff.mp hF
  have hfi : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact hf0 (funext h)
  obtain ⟨i, hfi⟩ := hfi
  have hi : Pi.single i (f i) ∈ F := diagonal_isolation F hsep f hf i
  obtain ⟨v, hv, hvf⟩ := Submodule.mem_map.mp hi
  have hvfi : e v i = f i := by simpa using congrFun hvf i
  have hj : ∀ j : H ⧸ A, Pi.single j (1 : ℂ) ∈ F := by
    intro j
    let g := (r j)⁻¹ * r i
    have hg : e (tau P g v) ∈ F := Submodule.mem_map.mpr ⟨tau P g v, S.apply_mem_toSubmodule g hv, rfl⟩
    have hgj : e (tau P g v) j = f i := by
      change v.val (r j * g) = f i
      simpa [g] using (he v i).symm.trans hvfi
    have hsingle := diagonal_isolation F hsep _ hg j
    have hscaled := F.smul_mem (f i)⁻¹ hsingle
    convert hscaled using 1
    ext k
    by_cases hkj : k = j
    · subst k; simp [hgj, hfi]
    · simp [Pi.single_apply, hkj]
  apply top_unique
  intro v hv
  have heF : e v ∈ F := by
    rw [← Finset.univ_sum_single (e v)]
    apply F.sum_mem
    intro j hj'
    have := F.smul_mem (e v j) (hj j)
    convert this using 1
    ext k
    by_cases hkj : k = j
    · subst k; simp
    · simp [Pi.single_apply, hkj]
  obtain ⟨u, hu, heuv⟩ := Submodule.mem_map.mp heF
  have : u = v := e.injective heuv
  exact this ▸ hu

theorem finite_heisenberg_induction {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) :
    Module.Finite ℂ (InducedModule P) ∧ SmoothRepresentation (tau P) ∧
      (tau P).IsIrreducible ∧ HasCentralCharacter T.C T.ω.toMonoidHom (tau P) ∧
      Module.finrank ℂ (InducedModule P) = (P.L.comap T.π).index ∧
      Module.finrank ℂ (InducedModule P) = Nat.sqrt (Nat.card D) := by
  refine ⟨tau_moduleFinite T P, tau_smooth T P, tau_irreducible T P,
    tau_hasCentralCharacter T P, tau_finrank_eq_index T P, ?_⟩
  rw [tau_finrank_eq_index T P,
    P.L.index_comap_of_surjective T.quotient_surjective]
  exact KPLocalHeisenbergPolarization.maximal_isotropic_index T.pairing
    T.alternating T.perfect P.L P.maximal

theorem stone_von_neumann_uniqueness {H D V : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D] [AddCommGroup V] [Module ℂ V]
    (T : LocalHeisenbergData H D) (P : Polarization T) (ρ : Representation ℂ H V)
    (hρ : ρ.IsIrreducible) (hsmooth : SmoothRepresentation ρ)
    (hcentral : HasCentralCharacter T.C T.ω.toMonoidHom ρ) :
    Nonempty (ρ.Equiv (tau P)) := by
  have hCindex : T.C.FiniteIndex := by
    rw [← T.quotient_kernel]
    infer_instance
  letI : T.C.FiniteIndex := hCindex
  letI : Module.Finite ℂ V :=
    KPLocalHeisenbergPolarization.finite_of_scalar_finite_index
      ρ hρ T.C T.ω.toMonoidHom hcentral
  obtain ⟨ℓ, hℓ, hcov⟩ :=
    KPLocalHeisenbergPolarization.exists_polarization_eigenfunctional
      T.C T.central T.π T.quotient_surjective T.quotient_kernel
      T.ω.toMonoidHom T.pairing T.alternating T.perfect
      T.commutator_mem T.commutator_pairing P.L P.maximal
      P.ωL.toMonoidHom P.extends_center ρ hρ hcentral
  obtain ⟨F, hF, _⟩ := KPLocalHeisenbergPolarization.coefficient_intertwiner
    (P.L.comap T.π) P.ωL.toMonoidHom ρ (tau P)
    (by intro g f x; rfl) ℓ hℓ hcov
  letI : ρ.IsIrreducible := hρ
  letI : (tau P).IsIrreducible := tau_irreducible T P
  exact ⟨F.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero F).resolve_right hF)⟩

theorem independence_of_polarization {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P Q : Polarization T) :
    Nonempty ((tau P).Equiv (tau Q)) := by
  obtain ⟨_, hsmooth, hirr, hcentral, _⟩ := finite_heisenberg_induction T P
  exact stone_von_neumann_uniqueness T Q (tau P) hirr hsmooth hcentral

def weylConjugate {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    {T : LocalHeisenbergData H D} (P : Polarization T) (w : H ≃ₜ* H) :
    Representation ℂ H (InducedModule P) := (tau P).comp w.toMulEquiv.toMonoidHom

private theorem smooth_comp {H V : Type*} [Group H] [TopologicalSpace H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (w : H ≃ₜ* H) (h : SmoothRepresentation ρ) :
    SmoothRepresentation (ρ.comp w.toMulEquiv.toMonoidHom) := by
  intro v
  obtain ⟨J, hJ⟩ := h v
  refine ⟨J.comap w.toMulEquiv.toMonoidHom w.continuous, ?_⟩
  intro j hj
  exact hJ (w j) hj

 def compSubrepresentationOrderIso {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) (w : H ≃* H) :
    Subrepresentation (ρ.comp w.toMonoidHom) ≃o Subrepresentation ρ where
  toFun S := ⟨S.toSubmodule, fun g v hv => by
    simpa using S.apply_mem_toSubmodule (w.symm g) hv⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (w g) hv⟩
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := by rfl

private theorem irreducible_comp {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) (w : H ≃* H)
    (h : ρ.IsIrreducible) : Representation.IsIrreducible (ρ.comp w.toMonoidHom) :=
  (compSubrepresentationOrderIso ρ w).isSimpleOrder_iff.mpr h

theorem weyl_conjugate_properties {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T)
    (w : H ≃ₜ* H) (wC : T.C ≃* T.C)
    (hwC : ∀ c : T.C, (wC c : H) = w (c : H)) :
    Module.Finite ℂ (InducedModule P) ∧ SmoothRepresentation (weylConjugate P w) ∧
      (weylConjugate P w).IsIrreducible ∧
      HasCentralCharacter T.C (T.ω.toMonoidHom.comp wC.toMonoidHom)
        (weylConjugate P w) ∧
      Module.finrank ℂ (InducedModule P) = Nat.sqrt (Nat.card D) := by
  obtain ⟨hfin, hsmooth, hirr, hcentral, _, hdim⟩ := finite_heisenberg_induction T P
  refine ⟨hfin, smooth_comp (tau P) w hsmooth,
    irreducible_comp (tau P) w.toMulEquiv hirr, ?_, hdim⟩
  intro c v
  change tau P (w (c : H)) v = _
  rw [← hwC c]
  exact hcentral (wC c) v

end DedekindZetaZeroFree.KPLocalStoneVonNeumann

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPictureAndHolomorphicFixedSpaces
section






namespace DedekindZetaZeroFree.KPLocalPrincipalSeriesRaw
noncomputable section
universe u v
variable {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]

def rightTranslation : Representation ℂ G (G → V) where
  toFun g :=
    { toFun := fun f x => f (x * g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

def Covariant (B : Subgroup G) (σ : Representation ℂ B V) (f : G → V) : Prop :=
  (∀ (b : B) (g : G), f ((b : G) * g) = σ b (f g)) ∧
  SmoothVector rightTranslation f

def CompactCovariant (B : Subgroup G) (L : OpenSubgroup G)
    (σ : Representation ℂ B V) (φ : L → V) : Prop :=
  (∀ (b : B) (k k' : L), (k' : G) = (b : G) * (k : G) → φ k' = σ b (φ k)) ∧
  SmoothVector rightTranslation φ

def compactExtension (B : Subgroup G) (L : OpenSubgroup G)
    (σ : Representation ℂ B V) (r : G → B) (k : G → L) (φ : L → V) : G → V :=
  fun g => σ (r g) (φ (k g))

def CompactFixed (L : OpenSubgroup G) (J : OpenSubgroup G) (φ : L → V) : Prop :=
  ∀ (j : J) (k k' : L), (k' : G) = (k : G) * (j : G) → φ k' = φ k

private theorem extension_restrict (B : Subgroup G) (L : OpenSubgroup G)
    (σ : Representation ℂ B V) (r : G → B) (k : G → L)
    (hr : ∀ l : L, r (l : G) = 1) (hk : ∀ l : L, k (l : G) = l)
    (φ : L → V) (l : L) : compactExtension B L σ r k φ l = φ l := by
  simp [compactExtension, hr, hk]

private theorem extension_covariance (B : Subgroup G) (L : OpenSubgroup G)
    (σ₀ σ : Representation ℂ B V) (r : G → B) (k : G → L)
    (hdec : ∀ g : G, g = (r g : G) * (k g : G))
    (hagree : ∀ b : B, (b : G) ∈ L → σ b = σ₀ b)
    (φ : L → V) (hφ : CompactCovariant B L σ₀ φ) :
    ∀ (b : B) (g : G), compactExtension B L σ r k φ ((b : G) * g) =
      σ b (compactExtension B L σ r k φ g) := by
  intro b g
  let a : B := (r ((b : G) * g))⁻¹ * b * r g
  have heq : (k ((b : G) * g) : G) = (a : G) * (k g : G) := by
    have h := hdec ((b : G) * g)
    conv at h => lhs; rhs; rw [hdec g]
    dsimp [a]
    apply (mul_left_cancel (a := (r ((b : G) * g) : G)))
    simpa [mul_assoc] using h.symm
  have ha : (a : G) ∈ L := by
    have hh : (a : G) = (k ((b : G) * g) : G) * (k g : G)⁻¹ := by
      rw [heq]; group
    rw [hh]
    exact L.mul_mem (k _).property (L.inv_mem (k _).property)
  have hv := hφ.1 a (k g) (k ((b : G) * g)) heq
  unfold compactExtension
  rw [hv, ← hagree a ha]
  change (σ (r ((b : G) * g)) * σ a) (φ (k g)) =
    (σ b * σ (r g)) (φ (k g))
  rw [← map_mul, ← map_mul]
  congr 2
  dsimp [a]
  group

private theorem extension_fixed (B : Subgroup G) (L : OpenSubgroup G)
    (σ : Representation ℂ B V) (r : G → B) (k : G → L)
    (hdec : ∀ g : G, g = (r g : G) * (k g : G))
    (hr : ∀ l : L, r (l : G) = 1) (hk : ∀ l : L, k (l : G) = l)
    (φ : L → V)
    (hcov : ∀ (b : B) (g : G), compactExtension B L σ r k φ ((b : G) * g) =
      σ b (compactExtension B L σ r k φ g))
    (J : OpenSubgroup G) (hJ : (J : Subgroup G) ≤ L) :
    CompactFixed L J φ ↔ ∀ j : J, rightTranslation (j : G)
      (compactExtension B L σ r k φ) = compactExtension B L σ r k φ := by
  constructor
  · intro hφ j
    funext g
    change compactExtension B L σ r k φ (g * (j : G)) = _
    let l' : L := ⟨(k g : G) * (j : G), L.mul_mem (k g).property (hJ j.property)⟩
    have hg : g * (j : G) = (r g : G) * (l' : G) := by
      dsimp [l']; rw [← mul_assoc, ← hdec g]
    rw [hg, hcov, extension_restrict B L σ r k hr hk φ l',
      hφ j (k g) l' rfl]
    rfl
  · intro hφ j l l' heq
    have hh := congrFun (hφ j) (l : G)
    change compactExtension B L σ r k φ ((l : G) * (j : G)) =
      compactExtension B L σ r k φ (l : G) at hh
    rw [← heq, extension_restrict B L σ r k hr hk φ l',
      extension_restrict B L σ r k hr hk φ l] at hh
    exact hh

theorem fixed_iwasawa_laws (B : Subgroup G) (L : OpenSubgroup G)
    (σ₀ σ : Representation ℂ B V) (r : G → B) (k : G → L)
    (hdec : ∀ g : G, g = (r g : G) * (k g : G))
    (hr : ∀ l : L, r (l : G) = 1) (hk : ∀ l : L, k (l : G) = l)
    (hagree : ∀ b : B, (b : G) ∈ L → σ b = σ₀ b) :
    CompactCovariant B L σ₀ 0 ∧
    (∀ φ ψ, CompactCovariant B L σ₀ φ → CompactCovariant B L σ₀ ψ →
      CompactCovariant B L σ₀ (φ + ψ)) ∧
    (∀ (c : ℂ) φ, CompactCovariant B L σ₀ φ → CompactCovariant B L σ₀ (c • φ)) ∧
    (∀ φ, CompactCovariant B L σ₀ φ → Covariant B σ (compactExtension B L σ r k φ)) ∧
    (∀ f, Covariant B σ f → CompactCovariant B L σ₀ (fun l => f (l : G))) ∧
    (∀ φ, (fun l : L => compactExtension B L σ r k φ (l : G)) = φ) ∧
    (∀ f, Covariant B σ f → compactExtension B L σ r k (fun l => f (l : G)) = f) ∧
    (∀ (J : OpenSubgroup G), (J : Subgroup G) ≤ L →
      ∀ φ, CompactCovariant B L σ₀ φ →
      (CompactFixed L J φ ↔
        ∀ j : J, rightTranslation (j : G) (compactExtension B L σ r k φ) =
          compactExtension B L σ r k φ)) := by
  have hres : ∀ φ, (fun l : L => compactExtension B L σ r k φ (l : G)) = φ := by
    intro φ; funext l
    exact extension_restrict B L σ r k hr hk φ l
  have hext : ∀ φ, CompactCovariant B L σ₀ φ → Covariant B σ
      (compactExtension B L σ r k φ) := by
    intro φ hφ
    have hc := extension_covariance B L σ₀ σ r k hdec hagree φ hφ
    refine ⟨hc, ?_⟩
    obtain ⟨K, hK⟩ := hφ.2
    let J : OpenSubgroup G :=
      ⟨(K : Subgroup L).map (L : Subgroup G).subtype, by
        change IsOpen (Subtype.val '' (K : Set L))
        exact K.isOpen.trans L.isOpen⟩
    have hJL : (J : Subgroup G) ≤ L := by
      rintro j ⟨l, hl, rfl⟩; exact l.property
    refine ⟨J, ?_⟩
    intro j hj
    apply (extension_fixed B L σ r k hdec hr hk φ hc J hJL).mp ?_ ⟨j, hj⟩
    intro j l l' heq
    obtain ⟨a, ha, he⟩ := j.property
    have hh := congrFun (hK a ha) l
    change φ (l * a) = φ l at hh
    have he' : l' = l * a := by
      apply Subtype.ext
      change (l' : G) = (l : G) * (a : G)
      change (a : G) = (j : G) at he
      rw [he]
      exact heq
    rw [he']; exact hh
  have hrest : ∀ f, Covariant B σ f → CompactCovariant B L σ₀ (fun l => f (l : G)) := by
    intro f hf
    constructor
    · intro b l l' heq
      have hb : (b : G) ∈ L := by
        have he : (b : G) = (l' : G) * (l : G)⁻¹ := by rw [heq]; group
        rw [he]; exact L.mul_mem l'.property (L.inv_mem l.property)
      change f (l' : G) = σ₀ b (f (l : G))
      rw [heq, hf.1, hagree b hb]
    · obtain ⟨J, hj⟩ := hf.2
      refine ⟨J.comap (L : Subgroup G).subtype continuous_subtype_val, ?_⟩
      intro j hmem
      funext l
      exact congrFun (hj (j : G) hmem) (l : G)
  refine ⟨?_, ?_, ?_, hext, hrest, hres, ?_, ?_⟩
  · exact ⟨by intros; simp, ⟨⊤, by intros; simp⟩⟩
  · intro φ ψ hφ hψ
    constructor
    · intro b l l' heq
      simp only [Pi.add_apply, hφ.1 b l l' heq, hψ.1 b l l' heq, map_add]
    · obtain ⟨Jφ, hjφ⟩ := hφ.2
      obtain ⟨Jψ, hjψ⟩ := hψ.2
      refine ⟨Jφ ⊓ Jψ, ?_⟩
      intro j hj
      change rightTranslation j (φ + ψ) = φ + ψ
      rw [map_add, hjφ j hj.1, hjψ j hj.2]
  · intro c φ hφ
    constructor
    · intro b l l' heq
      simp only [Pi.smul_apply, hφ.1 b l l' heq, map_smul]
    · obtain ⟨Jφ, hjφ⟩ := hφ.2
      refine ⟨Jφ, ?_⟩
      intro j hj
      change rightTranslation j (c • φ) = c • φ
      rw [map_smul, hjφ j hj]
  · intro f hf
    funext g
    change σ (r g) (f (k g : G)) = f g
    rw [← hf.1, ← hdec g]
  · intro J hJ φ hφ
    exact extension_fixed B L σ r k hdec hr hk φ (hext φ hφ).1 J hJ

def compactFixedSpace (B : Subgroup G) (L J : OpenSubgroup G)
    (σ₀ : Representation ℂ B V) : Submodule ℂ (L → V) where
  carrier := {φ | CompactCovariant B L σ₀ φ ∧ CompactFixed L J φ}
  zero_mem' := by
    constructor
    · exact ⟨by intros; simp, by
        exact ⟨⊤, by intros; simp⟩⟩
    · intro j l l' hh; rfl
  add_mem' := by
    rintro φ ψ ⟨hφ, fφ⟩ ⟨hψ, fψ⟩
    constructor
    · constructor
      · intro b l l' hh
        simp only [Pi.add_apply, hφ.1 b l l' hh, hψ.1 b l l' hh, map_add]
      · obtain ⟨Jφ, hjφ⟩ := hφ.2
        obtain ⟨Jψ, hjψ⟩ := hψ.2
        refine ⟨Jφ ⊓ Jψ, ?_⟩
        intro j hj
        change rightTranslation j (φ + ψ) = φ + ψ
        rw [map_add, hjφ j hj.1, hjψ j hj.2]
    · intro j l l' hh
      simp only [Pi.add_apply, fφ j l l' hh, fψ j l l' hh]
  smul_mem' := by
    rintro c φ ⟨hφ, fφ⟩
    constructor
    · constructor
      · intro b l l' hh
        simp only [Pi.smul_apply, hφ.1 b l l' hh, map_smul]
      · obtain ⟨Jφ, hjφ⟩ := hφ.2
        refine ⟨Jφ, ?_⟩
        intro j hj
        change rightTranslation j (c • φ) = c • φ
        rw [map_smul, hjφ j hj]
    · intro j l l' hh
      simp only [Pi.smul_apply, fφ j l l' hh]

theorem finite_level_and_holomorphic [IsTopologicalGroup G]
    (B : Subgroup G) (L J : OpenSubgroup G)
    (σ₀ : Representation ℂ B V) (hL : IsCompact (L : Set G))
    (hJ : (J : Subgroup G) ≤ L) [Module.Finite ℂ V]
    (σ : ℂ → Representation ℂ B V) (r : G → B) (k : G → L)
    (eval : V →ₗ[ℂ] ℂ)
    (hentire : ∀ (b : B) (v : V), Differentiable ℂ (fun s => eval (σ s b v))) :
    (∀ {U : Type (max u v)} [AddCommMonoid U] [Module ℂ U]
      (ev : U →ₗ[ℂ] compactFixedSpace B L J σ₀),
      Function.Injective ev → Module.Finite ℂ U) ∧
    (∀ (φ : compactFixedSpace B L J σ₀) (g x : G),
      Differentiable ℂ (fun s => eval (compactExtension B L (σ s) r k φ.val (x * g)))) := by
  constructor
  · intro U _ _ ev hev
    let K : Subgroup L := (J : Subgroup G).subgroupOf (L : Subgroup G)
    have hK : IsOpen (K : Set L) :=
      (J.isOpen).preimage continuous_subtype_val
    haveI : IsTopologicalGroup L :=
      Topology.IsInducing.subtypeVal.isTopologicalGroup (L : Subgroup G).subtype
    haveI : CompactSpace L := isCompact_iff_compactSpace.mp hL
    haveI : Finite (L ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
    let E : compactFixedSpace B L J σ₀ →ₗ[ℂ] ((L ⧸ K) → V) :=
      { toFun := fun φ q => φ.val (Quotient.out q)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hE : Function.Injective E := by
      intro φ ψ he
      apply Subtype.ext
      funext l
      let q : L ⧸ K := QuotientGroup.mk l
      have hj : ((l : G)⁻¹ * (Quotient.out q : L)) ∈ J := by
        have hmem : l⁻¹ * Quotient.out q ∈ K :=
          QuotientGroup.eq.mp (Quotient.out_eq q).symm
        exact hmem
      have hprod : (Quotient.out q : L) = (l : G) *
          ((⟨_, hj⟩ : J) : G) := by simp
      have hφ := φ.property.2 ⟨_, hj⟩ l (Quotient.out q) hprod
      have hψ := ψ.property.2 ⟨_, hj⟩ l (Quotient.out q) hprod
      exact hφ.symm.trans ((congrFun he q).trans hψ)
    haveI : Module.Finite ℂ ((L ⧸ K) → V) := inferInstance
    haveI : Module.Finite ℂ (compactFixedSpace B L J σ₀) :=
      Module.Finite.of_injective E hE
    exact Module.Finite.of_injective ev hev
  · intro φ g x
    exact hentire (r (x * g)) (φ.val (k (x * g)))
end
end DedekindZetaZeroFree.KPLocalPrincipalSeriesRaw

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.PGL2BorelAndFlagSpace
section







section

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneInductionRaw

open scoped Topology NNReal Matrix OnePoint Classical
open IsDedekindDomain NumberField MeasureTheory

variable (F : Type*) [Field F] [NumberField F]
  (v : HeightOneSpectrum (RingOfIntegers F))

abbrev LocalField := v.adicCompletion F
abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) (LocalField F v)
abbrev PGL2 := Matrix.ProjGenLinGroup (Fin 2) (LocalField F v)

instance pglTopology : TopologicalSpace (PGL2 F v) := by
  unfold PGL2 Matrix.ProjGenLinGroup
  infer_instance

instance pglTopologicalGroup : IsTopologicalGroup (PGL2 F v) := by
  letI : IsTopologicalGroup (GL2 F v) := by
    change IsTopologicalGroup (Matrix (Fin 2) (Fin 2) (LocalField F v))ˣ
    infer_instance
  unfold PGL2 Matrix.ProjGenLinGroup
  exact QuotientGroup.instIsTopologicalGroup (Subgroup.center (GL2 F v))

private lemma mul_scalar_apply (A : GL2 F v) (u : (LocalField F v)ˣ) (i j : Fin 2) :
    (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) i j = A i j * (u : LocalField F v) := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]

 lemma mul_entry (A B : GL2 F v) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

 lemma diag_ne_zero {A : GL2 F v} (hu : A 1 0 = 0) : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) (LocalField F v)).det ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero A
  rw [Matrix.det_fin_two] at hdet
  rw [show (A : Matrix (Fin 2) (Fin 2) (LocalField F v)) 1 0 = 0 from hu,
    mul_zero, sub_zero] at hdet
  exact mul_ne_zero_iff.mp hdet

 lemma inv_entry_zero {A : GL2 F v} (hu : A 1 0 = 0) : (A⁻¹) 1 0 = 0 := by
  have h11 : A 1 1 ≠ 0 := (diag_ne_zero F v hu).2
  have hmul : ((A : Matrix (Fin 2) (Fin 2) (LocalField F v)) *
      ((A⁻¹ : GL2 F v) : Matrix (Fin 2) (Fin 2) (LocalField F v))) 1 0 = 0 := by
    have h := congr_arg
      (fun g : GL2 F v => (g : Matrix (Fin 2) (Fin 2) (LocalField F v)) 1 0)
      (mul_inv_cancel A)
    simpa using h
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  simp only [hu, zero_mul, zero_add, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
    reduceIte] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left h11

 lemma inv_entry_zero' {A : GL2 F v} (hu : A 1 0 = 0) (hv : A 0 1 = 0) :
    (A⁻¹) 0 1 = 0 := by
  have h00 : A 0 0 ≠ 0 := (diag_ne_zero F v hu).1
  have hmul : ((A : Matrix (Fin 2) (Fin 2) (LocalField F v)) *
      ((A⁻¹ : GL2 F v) : Matrix (Fin 2) (Fin 2) (LocalField F v))) 0 1 = 0 := by
    have h := congr_arg
      (fun g : GL2 F v => (g : Matrix (Fin 2) (Fin 2) (LocalField F v)) 0 1)
      (mul_inv_cancel A)
    simpa using h
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  simp only [hv, zero_mul, add_zero, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
    reduceIte] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left h00

def upperBorel : Subgroup (PGL2 F v) where
  carrier := {g | ∃ A : GL2 F v, Matrix.ProjGenLinGroup.mk A = g ∧ A 1 0 = 0}
  one_mem' := by
    refine ⟨1, ?_, ?_⟩ <;> simp
  mul_mem' := by
    rintro a b ⟨A, hA, huA⟩ ⟨B, hB, huB⟩
    refine ⟨A * B, ?_, ?_⟩
    · rw [map_mul, hA, hB]
    · rw [mul_entry, huA, huB, mul_zero, zero_mul, add_zero]
  inv_mem' := by
    rintro a ⟨A, hA, huA⟩
    exact ⟨A⁻¹, by rw [map_inv, hA], inv_entry_zero F v huA⟩

def diagonalTorus : Subgroup (PGL2 F v) where
  carrier := {g | ∃ A : GL2 F v,
    Matrix.ProjGenLinGroup.mk A = g ∧ A 1 0 = 0 ∧ A 0 1 = 0}
  one_mem' := by
    refine ⟨1, ?_, ?_, ?_⟩ <;> simp
  mul_mem' := by
    rintro a b ⟨A, hA, huA, hvA⟩ ⟨B, hB, huB, hvB⟩
    refine ⟨A * B, ?_, ?_, ?_⟩
    · rw [map_mul, hA, hB]
    · rw [mul_entry, huA, huB, mul_zero, zero_mul, add_zero]
    · rw [mul_entry, hvA, hvB, mul_zero, zero_mul, add_zero]
  inv_mem' := by
    rintro a ⟨A, hA, huA, hvA⟩
    exact ⟨A⁻¹, by rw [map_inv, hA], inv_entry_zero F v huA, inv_entry_zero' F v huA hvA⟩

 lemma scalar_entries_eq_one {A : GL2 F v}
    (hA : Matrix.ProjGenLinGroup.mk A = 1) : A 0 0 = A 1 1 := by
  have hmem : A ∈ Subgroup.center (GL2 F v) := Matrix.ProjGenLinGroup.mk_eq_one.mp hA
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmem
  obtain ⟨u, rfl⟩ := hmem
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]

 lemma choose_ratio_eq (b : upperBorel F v) (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A = b.val) (hu : A 1 0 = 0) :
    (Classical.choose b.property) 0 0 / (Classical.choose b.property) 1 1 = A 0 0 / A 1 1 := by
  obtain ⟨u, hu_eq⟩ := (Matrix.ProjGenLinGroup.mk_eq_mk_iff (g₁ := A)
    (g₂ := Classical.choose b.property)).mp
      (by rw [hA, (Classical.choose_spec b.property).1])
  have h00 : (Classical.choose b.property) 0 0 = A 0 0 * (u : LocalField F v) := by
    rw [← hu_eq, mul_scalar_apply]
  have h11 : (Classical.choose b.property) 1 1 = A 1 1 * (u : LocalField F v) := by
    rw [← hu_eq, mul_scalar_apply]
  rw [h00, h11]
  exact mul_div_mul_right _ _ u.ne_zero

def borelRatio : upperBorel F v →* (LocalField F v)ˣ where
  toFun b :=
    let A := Classical.choose b.property
    Units.mk0 (A 0 0 / A 1 1) (by
      have hu : A 1 0 = 0 := (Classical.choose_spec b.property).2
      exact div_ne_zero (diag_ne_zero F v hu).1 (diag_ne_zero F v hu).2)
  map_one' := by
    apply Units.ext
    have hspec := Classical.choose_spec (1 : upperBorel F v).property
    have hA : Matrix.ProjGenLinGroup.mk (Classical.choose (1 : upperBorel F v).property) = 1 := by
      rw [hspec.1]; rfl
    have heq := scalar_entries_eq_one F v hA
    have hne : (Classical.choose (1 : upperBorel F v).property) 0 0 ≠ 0 :=
      (diag_ne_zero F v hspec.2).1
    show (Classical.choose (1 : upperBorel F v).property) 0 0 /
      (Classical.choose (1 : upperBorel F v).property) 1 1 = 1
    rw [← heq]
    exact div_self hne
  map_mul' := by
    intro b c
    apply Units.ext
    have hbc : Matrix.ProjGenLinGroup.mk
        (Classical.choose b.property * Classical.choose c.property) = (b * c).val := by
      rw [map_mul, (Classical.choose_spec b.property).1, (Classical.choose_spec c.property).1]
      rfl
    have hu : (Classical.choose b.property * Classical.choose c.property) 1 0 = 0 := by
      rw [mul_entry, (Classical.choose_spec b.property).2, (Classical.choose_spec c.property).2,
        mul_zero, zero_mul, add_zero]
    have hmain := choose_ratio_eq F v (b * c) _ hbc hu
    have hb := choose_ratio_eq F v b (Classical.choose b.property)
      (Classical.choose_spec b.property).1 (Classical.choose_spec b.property).2
    have hc := choose_ratio_eq F v c (Classical.choose c.property)
      (Classical.choose_spec c.property).1 (Classical.choose_spec c.property).2
    show (Classical.choose (b * c).property) 0 0 / (Classical.choose (b * c).property) 1 1 =
      (Classical.choose b.property) 0 0 / (Classical.choose b.property) 1 1 *
      ((Classical.choose c.property) 0 0 / (Classical.choose c.property) 1 1)
    rw [hmain, hb, hc]
    have huAb := (Classical.choose_spec b.property).2
    have huAc := (Classical.choose_spec c.property).2
    rw [mul_entry, mul_entry, huAc, huAb]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [div_mul_div_comm]

theorem borelRatio_eq (b : upperBorel F v) (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A = b.val) (hupper : A 1 0 = 0) :
    (borelRatio F v b : LocalField F v) = A 0 0 / A 1 1 := by
  have := choose_ratio_eq F v b A hA hupper
  simpa [borelRatio] using this

end DedekindZetaZeroFree.KPRankOneInductionRaw

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneInductionRaw

open scoped Topology NNReal Matrix OnePoint Classical
open IsDedekindDomain NumberField MeasureTheory
variable (F : Type*) [Field F] [NumberField F]
  (v : HeightOneSpectrum (RingOfIntegers F))

def localAbs : (LocalField F v)ˣ →* (ℝ≥0)ˣ where
  toFun y := Units.mk0 ‖(y : LocalField F v)‖₊ (by
    simp only [ne_eq, ← NNReal.coe_eq_zero, coe_nnnorm, norm_ne_zero_iff]
    exact Units.ne_zero y)
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp

def ordinaryDelta : upperBorel F v →* (ℝ≥0)ˣ :=
  (localAbs F v).comp (borelRatio F v)

theorem ordinaryDelta_eq (b : upperBorel F v) (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A = b.val) (hupper : A 1 0 = 0) :
    ((ordinaryDelta F v b : ℝ≥0) : ℝ) = ‖A 0 0 / A 1 1‖ := by
  have h1 : (ordinaryDelta F v b : ℝ≥0) = ‖(borelRatio F v b : LocalField F v)‖₊ := by
    simp [ordinaryDelta, localAbs]
  rw [h1, borelRatio_eq F v b A hA hupper, coe_nnnorm]

private theorem representative_upper (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A ∈ upperBorel F v) : A 1 0 = 0 := by
  obtain ⟨B, hB, hu⟩ := hA
  obtain ⟨t, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hB
  simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.mul_diagonal, hu] using hu

private theorem norm_lc {X : Type*} [TopologicalSpace X]
    (f : X → LocalField F v) (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    IsLocallyConstant (fun x => ‖f x‖₊) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have he : ∀ᶠ z in 𝓝 x, ‖f z - f x‖ < ‖f x‖ :=
    ((isOpen_lt (hf.sub continuous_const).norm continuous_const).mem_nhds
      (by
        change ‖f x - f x‖ < ‖f x‖
        rw [sub_self, norm_zero]
        exact norm_pos_iff.mpr (hn x)))
  filter_upwards [he] with z hz
  apply NNReal.coe_injective
  change ‖f z‖ = ‖f x‖
  have h := IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (x := f z) (y := -f x) (by
      simpa [sub_eq_add_neg] using hz.trans_le (le_max_right ‖f z‖ ‖f x‖))
  simpa using h

private theorem delta_lc : IsLocallyConstant (ordinaryDelta F v) := by
  let p : GL2 F v → PGL2 F v := Matrix.ProjGenLinGroup.mk
  let S : Set (PGL2 F v) := upperBorel F v
  have hp : IsOpenQuotientMap p := QuotientGroup.isOpenQuotientMap_mk
  have hq := (hp.restrictPreimage S).isQuotientMap
  let r : (p ⁻¹' S) → LocalField F v := fun A => A.val 0 0 / A.val 1 1
  have hr (A : p ⁻¹' S) :
      (borelRatio F v (S.restrictPreimage p A) : LocalField F v) = r A := by
    exact borelRatio_eq F v _ A.val rfl (representative_upper F v A.val A.property)
  have hn (A : p ⁻¹' S) : r A ≠ 0 := by
    rw [← hr A]
    exact Units.ne_zero _
  have hd (A : p ⁻¹' S) : A.val 1 1 ≠ 0 := by
    exact (div_ne_zero_iff.mp (hn A)).2
  have hval : Continuous (fun A : p ⁻¹' S =>
      (A.val : Matrix (Fin 2) (Fin 2) (LocalField F v))) :=
    (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (LocalField F v))).comp
      continuous_subtype_val
  have hc : Continuous r := by
    apply Continuous.div
    · exact (continuous_apply 0).comp ((continuous_apply 0).comp hval)
    · exact (continuous_apply 1).comp ((continuous_apply 1).comp hval)
    · exact hd
  have hl := norm_lc F v r hc hn
  have hcDelta : IsLocallyConstant ((ordinaryDelta F v) ∘ S.restrictPreimage p) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro A
    filter_upwards [hl.eventually_eq A] with B hB
    apply Units.ext
    change ‖(borelRatio F v (S.restrictPreimage p B) : LocalField F v)‖₊ =
      ‖(borelRatio F v (S.restrictPreimage p A) : LocalField F v)‖₊
    simpa only [hr] using hB
  intro U
  apply hq.isCoinducing.isOpen_preimage.mp
  exact hcDelta U

theorem ordinaryDelta_locallyConstant : IsLocallyConstant (ordinaryDelta F v) := by
  exact delta_lc F v

def halfModulus {B : Type*} [Group B] (δ : B →* (ℝ≥0)ˣ) : B →* (ℝ≥0)ˣ where
  toFun b := Units.mk0 (NNReal.sqrt (δ b : ℝ≥0)) (by
    rw [Ne, NNReal.sqrt_eq_zero]
    exact Units.ne_zero (δ b))
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp [MonoidHom.map_mul, NNReal.sqrt_mul]

theorem halfModulus_eq {B : Type*} [Group B] (δ : B →* (ℝ≥0)ˣ) (b : B) :
    ((halfModulus δ b : ℝ≥0) : ℝ) = Real.sqrt ((δ b : ℝ≥0) : ℝ) := by
  simp [halfModulus, Real.coe_sqrt]

theorem halfModulus_locallyConstant {B : Type*} [Group B] [TopologicalSpace B]
    (δ : B →* (ℝ≥0)ˣ) (hδ : IsLocallyConstant δ) :
    IsLocallyConstant (halfModulus δ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b
  filter_upwards [hδ.eventually_eq b] with y hy
  apply Units.ext
  simp only [halfModulus, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, hy]

end DedekindZetaZeroFree.KPRankOneInductionRaw

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneInductionRaw

open scoped Topology NNReal Matrix OnePoint Classical
open IsDedekindDomain NumberField MeasureTheory Topology Filter
variable (F : Type*) [Field F] [NumberField F]
  (v : HeightOneSpectrum (RingOfIntegers F))

theorem upperBorel_closed : IsClosed (upperBorel F v : Set (PGL2 F v)) := by
  have hp : Topology.IsQuotientMap (Matrix.ProjGenLinGroup.mk : GL2 F v → PGL2 F v) :=
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap
  apply hp.isClosed_preimage.mp
  have he : (Matrix.ProjGenLinGroup.mk : GL2 F v → PGL2 F v) ⁻¹'
      (upperBorel F v : Set (PGL2 F v)) = {A | A 1 0 = 0} := by
    ext A
    constructor
    · rintro ⟨B, hB, hu⟩
      obtain ⟨t, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hB
      simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar, Matrix.mul_diagonal, hu] using hu
    · intro h
      exact ⟨A, rfl, h⟩
  rw [he]
  apply isClosed_eq _ continuous_const
  exact (continuous_apply 0).comp ((continuous_apply 1).comp
    (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (LocalField F v))))

 def q (A : GL2 F v) : SectionCosetSpace (upperBorel F v) :=
  Quotient.mk _ (Matrix.ProjGenLinGroup.mk A)
private theorem rep_upper (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A ∈ upperBorel F v) : A 1 0 = 0 := by
  obtain ⟨B, hB, hu⟩ := hA
  obtain ⟨t, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hB
  simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.mul_diagonal, hu] using hu
private theorem q_eq (A B : GL2 F v) : q F v A = q F v B ↔ (B * A⁻¹) 1 0 = 0 := by
  rw [q, q, Quotient.eq, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul]
  exact ⟨rep_upper F v _, fun h => ⟨_, rfl, h⟩⟩
 def chart (x : LocalField F v) : GL2 F v :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;x,1] (by simp [Matrix.det_fin_two])
 def alt (x : LocalField F v) : GL2 F v :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,1;1,x] (by simp [Matrix.det_fin_two])
 def altInv (x : LocalField F v) : GL2 F v :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-x,1;1,0] (by simp [Matrix.det_fin_two])
private theorem chart_inv (x : LocalField F v) : (chart F v x)⁻¹ = chart F v (-x) := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [chart, Matrix.mul_apply, Fin.sum_univ_two]
private theorem alt_inv (x : LocalField F v) : (alt F v x)⁻¹ = altInv F v x := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [alt, altInv, Matrix.mul_apply, Fin.sum_univ_two]
 def flagRep : OnePoint (LocalField F v) → SectionCosetSpace (upperBorel F v) :=
  fun p => p.elim (q F v (alt F v 0)) (fun x => q F v (chart F v x))
 theorem flagRep_inj : Function.Injective (flagRep F v) := by
  intro x y h
  cases x <;> cases y
  · rfl
  · change q F v (alt F v 0) = q F v (chart F v _) at h
    rw [q_eq, alt_inv] at h
    simpa [chart, altInv, Matrix.mul_apply, Fin.sum_univ_two] using h
  · change q F v (chart F v _) = q F v (alt F v 0) at h
    rw [q_eq, chart_inv] at h
    simpa [chart, alt, Matrix.mul_apply, Fin.sum_univ_two] using h
  · change q F v (chart F v _) = q F v (chart F v _) at h
    rw [q_eq, chart_inv] at h
    simp [chart, Matrix.mul_apply, Fin.sum_univ_two] at h
    congr 1
    linear_combination -h
 theorem flagRep_surj : Function.Surjective (flagRep F v) := by
  intro x
  induction x using Quotient.inductionOn with | h g =>
  induction g using Quotient.inductionOn with | h A =>
  by_cases hd : A 1 1 = 0
  · refine ⟨∞, ?_⟩
    change q F v (alt F v 0) = q F v A
    rw [q_eq, alt_inv]
    simp [altInv, Matrix.mul_apply, Fin.sum_univ_two, hd]
  · refine ⟨↑(A 1 0 / A 1 1), ?_⟩
    change q F v (chart F v _) = q F v A
    rw [q_eq, chart_inv]
    simp [chart, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
private theorem chart_cont : Continuous (chart F v) := by
  rw [Units.continuous_iff]
  constructor
  · change Continuous (fun x : LocalField F v => (!![1,0;x,1] : Matrix _ _ _))
    fun_prop
  · simp only [chart_inv]
    change Continuous (fun x : LocalField F v => (!![1,0;-x,1] : Matrix _ _ _))
    fun_prop
private theorem alt_cont : Continuous (alt F v) := by
  rw [Units.continuous_iff]
  constructor
  · change Continuous (fun x : LocalField F v => (!![0,1;1,x] : Matrix _ _ _))
    fun_prop
  · simp only [alt_inv]
    change Continuous (fun x : LocalField F v => (!![-x,1;1,0] : Matrix _ _ _))
    fun_prop
private theorem q_cont : Continuous (q F v) :=
  continuous_quot_mk.comp QuotientGroup.continuous_mk
private theorem flagRep_alt (x : LocalField F v) (hx : x ≠ 0) :
    flagRep F v (↑x) = q F v (alt F v x⁻¹) := by
  change q F v (chart F v x) = q F v (alt F v x⁻¹)
  rw [q_eq, chart_inv]
  simp [chart, alt, Matrix.mul_apply, Fin.sum_univ_two, hx]
 theorem flagRep_cont : Continuous (flagRep F v) := by
  rw [OnePoint.continuous_iff]
  constructor
  · have h := ((q_cont F v).comp (alt_cont F v)).tendsto 0
    have hi : Tendsto (fun x : LocalField F v => x⁻¹)
        (coclosedCompact (LocalField F v)) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    apply (h.comp hi).congr'
    have hn : ∀ᶠ x : LocalField F v in coclosedCompact (LocalField F v), x ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact (isCompact_singleton : IsCompact ({0} : Set (LocalField F v))).compl_mem_cocompact
    filter_upwards [hn] with x hx
    exact (flagRep_alt F v x hx).symm
  · exact (q_cont F v).comp (chart_cont F v)

def ordinaryFlagHomeomorph : SectionCosetSpace (upperBorel F v) ≃ₜ
    OnePoint (LocalField F v) := by
  letI : IsClosed (upperBorel F v : Set (PGL2 F v)) := upperBorel_closed F v
  letI : T2Space (SectionCosetSpace (upperBorel F v)) := by
    change T2Space (Quotient (MulAction.orbitRel (upperBorel F v) (PGL2 F v)))
    infer_instance
  exact (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (flagRep F v) ⟨flagRep_inj F v, flagRep_surj F v⟩)
    (flagRep_cont F v)).symm

theorem diagonalMatrix_det_ne_zero (y : (LocalField F v)ˣ) :
    Matrix.det (!![(y : LocalField F v), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField F v)) ≠ 0 := by
  simp [Matrix.det_fin_two]

def diagonalMatrix (y : (LocalField F v)ˣ) : GL2 F v :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(y : LocalField F v), 0; 0, 1] (by exact diagonalMatrix_det_ne_zero F v y)

theorem upperRootMatrix_det_ne_zero (x : LocalField F v) :
    Matrix.det (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField F v)) ≠ 0 := by
  simp [Matrix.det_fin_two]

def upperRootMatrix (x : LocalField F v) : GL2 F v :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by exact upperRootMatrix_det_ne_zero F v x)

def diagonalElement (y : (LocalField F v)ˣ) : PGL2 F v :=
  Matrix.ProjGenLinGroup.mk (diagonalMatrix F v y)

def upperRootElement (x : LocalField F v) : PGL2 F v :=
  Matrix.ProjGenLinGroup.mk (upperRootMatrix F v x)

theorem diagonalElement_mem (y : (LocalField F v)ˣ) :
    diagonalElement F v y ∈ upperBorel F v := by
  exact ⟨diagonalMatrix F v y, rfl, by simp [diagonalMatrix]⟩

theorem upperRootElement_mem (x : LocalField F v) :
    upperRootElement F v x ∈ upperBorel F v := by
  exact ⟨upperRootMatrix F v x, rfl, by simp [upperRootMatrix]⟩

theorem ordinaryDelta_upperRoot (x : LocalField F v) :
    ordinaryDelta F v ⟨upperRootElement F v x, upperRootElement_mem F v x⟩ = 1 := by
  change localAbs F v (borelRatio F v _) = 1
  have h : borelRatio F v ⟨upperRootElement F v x, upperRootElement_mem F v x⟩ = 1 := by
    apply Units.ext
    simpa [upperRootMatrix] using borelRatio_eq F v
      ⟨upperRootElement F v x, upperRootElement_mem F v x⟩ (upperRootMatrix F v x) rfl
      (by simp [upperRootMatrix])
  rw [h, map_one]

def ordinaryUpperRootHom : Multiplicative (LocalField F v) →* PGL2 F v where
  toFun x := upperRootElement F v (Multiplicative.toAdd x)
  map_one' := by
    have h : upperRootMatrix F v 0 = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [upperRootMatrix]
    change Matrix.ProjGenLinGroup.mk (upperRootMatrix F v 0) = 1
    rw [h, map_one]
  map_mul' := by
    intro x z
    have h : upperRootMatrix F v (Multiplicative.toAdd x + Multiplicative.toAdd z) =
        upperRootMatrix F v (Multiplicative.toAdd x) * upperRootMatrix F v (Multiplicative.toAdd z) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [upperRootMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    change Matrix.ProjGenLinGroup.mk (upperRootMatrix F v (Multiplicative.toAdd x + Multiplicative.toAdd z)) = _
    rw [h, map_mul]
    rfl

end DedekindZetaZeroFree.KPRankOneInductionRaw

end

end

end
