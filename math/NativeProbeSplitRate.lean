module

public import NativeProbeRootsAlgebra
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. The independent fair quadratic characters of two distinct
roots in one physical split attempt, even conditional on the high coefficients. -/
noncomputable section
namespace NativeProbeSplitRate

open Polynomial Finset PrivateVirtualUniform
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

def values {E : Type*} [Field E] (s t : E) (distinct : t≠s) (u v : E) : E×E ≃ E×E where
  toFun z := (z.1+z.2*s+u,z.1+z.2*t+v)
  invFun y :=
    let slope := (y.2-y.1-v+u)/(t-s)
    (y.1-u-slope*s,slope)
  left_inv := by
    intro z
    have d : t-s≠0 := sub_ne_zero.mpr distinct
    have h : (z.1+z.2*t+v - (z.1+z.2*s+u) - v + u)/(t-s) = z.2 := by
      apply (div_eq_iff d).mpr
      ring
    apply Prod.ext
    · change z.1+z.2*s+u-u-((z.1+z.2*t+v-(z.1+z.2*s+u)-v+u)/(t-s))*s=z.1
      rw [h]
      ring
    · exact h
  right_inv := by
    intro y
    let l := (y.2-y.1-v+u)/(t-s)
    have w : l*(t-s)=y.2-y.1-v+u := div_mul_cancel₀ _ (sub_ne_zero.mpr distinct)
    apply Prod.ext
    · change y.1-u-l*s+l*s+u=y.1
      ring
    · change y.1-u-l*s+l*t+v=y.2
      calc
        _ = y.1-u+l*(t-s)+v := by ring
        _ = _ := by rw [w]; ring
variable (p : ℕ) [Fact p.Prime]

private abbrev Cplus := (univ : Finset (ZMod p)).filter (fun z => quadraticChar (ZMod p) z = 1)
private abbrev Cminus := (univ : Finset (ZMod p)).filter (fun z => quadraticChar (ZMod p) z = -1)

private theorem card_signs (odd : p≠2) :
    (Cplus p).card = (Cminus p).card ∧ 2*(Cplus p).card = p-1 := by
  have odd' : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one odd'
  have an : a≠0 := by
    intro z
    rw [z,quadraticChar_zero] at ha
    norm_num at ha
  have hInv : quadraticChar (ZMod p) a⁻¹ = -1 := by
    have e := congrArg (quadraticChar (ZMod p)) (inv_mul_cancel₀ an)
    rw [map_mul,ha,map_one] at e
    linarith
  let e : ↥(Cplus p) ≃ ↥(Cminus p) :=
    { toFun := fun z => by
        refine ⟨a*z.val,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        rw [map_mul,ha,(mem_filter.mp z.property).2,mul_one]
      invFun := fun z => by
        refine ⟨a⁻¹*z.val,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        rw [map_mul,hInv,(mem_filter.mp z.property).2]
        decide
      left_inv := fun z => by
        apply Subtype.ext
        change a⁻¹*(a*z.val)=z.val
        rw [← mul_assoc,inv_mul_cancel₀ an,one_mul]
      right_inv := fun z => by
        apply Subtype.ext
        change a*(a⁻¹*z.val)=z.val
        rw [← mul_assoc,mul_inv_cancel₀ an,one_mul] }
  have eq : (Cplus p).card = (Cminus p).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have dis : Disjoint (Cplus p) (Cminus p) := Finset.disjoint_left.mpr (by
    intro a hp hm
    have bad : (1:ℤ) = -1 := ((mem_filter.mp hp).2).symm.trans (mem_filter.mp hm).2
    contradiction)
  have parts : Cplus p ∪ Cminus p = (univ : Finset (ZMod p)).erase 0 := by
    ext z
    simp only [mem_union,mem_filter,mem_univ,true_and,mem_erase, and_true]
    constructor
    · intro h eqz
      rw [eqz,quadraticChar_zero] at h
      norm_num at h
    · exact quadraticChar_dichotomy
  have count := card_union_of_disjoint dis
  rw [parts,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,← eq] at count
  exact ⟨eq, by omega⟩

private theorem neg_one_ne_one (big : 2<p) : (-(1:ZMod p)) ≠ 1 := by
  intro e
  have z : (2 : ZMod p)=0 := by linear_combination -e
  have dvd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast z)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) big) dvd

def opposite (u v : ZMod p) : Prop :=
  (quadraticChar (ZMod p) u=1 ∧ quadraticChar (ZMod p) v = -1) ∨
    (quadraticChar (ZMod p) v=1 ∧ quadraticChar (ZMod p) u = -1)

theorem opposite_probability (big : 2<p) :
    prob (fun z : ZMod p×ZMod p => opposite p z.1 z.2) = ((p:ℝ)-1)^2/(2*(p:ℝ)^2) := by
  have odd : p≠2 := big.ne'
  obtain ⟨same,k⟩ := card_signs p odd
  let plus := (Cplus p) ×ˢ (Cminus p)
  let minus := (Cminus p) ×ˢ (Cplus p)
  have shape : (univ : Finset (ZMod p×ZMod p)).filter (fun z=>opposite p z.1 z.2) = plus ∪ minus := by
    ext z
    dsimp only [plus,minus]
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_product,Cplus,Cminus]
    change opposite p z.1 z.2 ↔ _
    exact or_congr Iff.rfl and_comm
  have dis : Disjoint plus minus := Finset.disjoint_left.mpr (by
    intro z hp hm
    have h : (1:ℤ) = -1 := ((mem_filter.mp (mem_product.mp hp).1).2).symm.trans
      ((mem_filter.mp (mem_product.mp hm).1).2)
    contradiction)
  have _pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have words : (p:ℝ)-1 = 2*((Cplus p).card:ℝ) := by
    have h : (p:ℝ)=2*((Cplus p).card:ℝ)+1 := by
      exact_mod_cast (show p=2*(Cplus p).card+1 by omega)
    linarith
  rw [prob_card,shape,card_union_of_disjoint dis]
  dsimp only [plus,minus]
  rw [card_product,card_product,← same,
    Nat.cast_add,Nat.cast_mul,Fintype.card_prod,ZMod.card,Nat.cast_mul,words]
  field_simp
  ring

theorem physical_attempt (big : 2<p) (f tail : (ZMod p)[X]) (s t : ZMod p)
    (distinct : t≠s) (hs : IsRoot f s) (ht : IsRoot f t) :
    (2/9 : ℝ) ≤ prob (fun z : ZMod p×ZMod p =>
      let a := C z.1 + C z.2 * X + tail
      ¬ IsUnit (NativeProbeRootsAlgebra.splitFactor f a) ∧
        ¬ f ∣ NativeProbeRootsAlgebra.splitFactor f a) := by
  let E := values s t distinct (eval s tail) (eval t tail)
  let event (z : ZMod p×ZMod p) :=
    let a := C z.1 + C z.2*X + tail
    ¬ IsUnit (NativeProbeRootsAlgebra.splitFactor f a) ∧
      ¬ f ∣ NativeProbeRootsAlgebra.splitFactor f a
  have oddChar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact big.ne'
  have card : Fintype.card (ZMod p)=p := ZMod.card p
  have pr : p.Prime := Fact.out
  have od := pr.odd_of_ne_two big.ne'
  have exponent : p/2=(p-1)/2 := by
    obtain ⟨i,hi⟩ := od
    omega
  have inclusion : ∀ z : ZMod p×ZMod p, opposite p (E z).1 (E z).2 → event z := by
    intro z h
    let a := C z.1 + C z.2*X + tail
    have sv : (E z).1 = eval s a := by simp [E,values,a]
    have tv : (E z).2 = eval t a := by simp [E,values,a]
    rw [sv,tv] at h
    have positive (b : ZMod p) (hb : quadraticChar (ZMod p) b=1) : b^((p-1)/2)=1 := by
      have e := quadraticChar_eq_pow_of_char_ne_two' oddChar b
      simpa only [card,exponent,hb,Int.cast_one] using e.symm
    have negative (b : ZMod p) (hb : quadraticChar (ZMod p) b = -1) : b^((p-1)/2) ≠ 1 := by
      have e := quadraticChar_eq_pow_of_char_ne_two' oddChar b
      have n : b^((p-1)/2) = (-1:ZMod p) := by
        simpa only [card,exponent,hb,Int.cast_neg,Int.cast_one] using e.symm
      rw [n]
      exact neg_one_ne_one p big
    rcases h with hv|hv
    · exact (NativeProbeRootsAlgebra.genuine_split f a s t hs ht (positive _ hv.1) (negative _ hv.2)).2
    · exact (NativeProbeRootsAlgebra.genuine_split f a t s ht hs (positive _ hv.1) (negative _ hv.2)).2
  have prior := prob_equiv E (fun z => opposite p z.1 z.2)
  change (2/9 : ℝ) ≤ prob event
  rw [opposite_probability p big] at prior
  have lower : (2/9 : ℝ) ≤ ((p:ℝ)-1)^2/(2*(p:ℝ)^2) := by
    have pp : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3≤p)
    have _pos : 0 < (p:ℝ) := by linarith
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith) (show 0 ≤ 5*(p:ℝ)-3 by linarith)
    nlinarith only [h]
  rw [← prior] at lower
  exact lower.trans (prob_mono inclusion)

end NativeProbeSplitRate
