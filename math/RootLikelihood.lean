module

public import GaussianFibres
public import RootSystems

@[expose] public section

/-! Astra 6.2. Discrete-Gaussian probability of coefficient congruences. -/
noncomputable section
open GaussianFibres
namespace RootLikelihood

def integersAbove (m : ℕ) (hm : 0<m) (a : ZMod m) :
    ℤ ≃ {z : ℤ // (z : ZMod m)=a} := by
  let v : ℤ := ZMod.cast a
  have hv : (v : ZMod m)=a := ZMod.intCast_zmod_cast a
  let f := fun t : ℤ => v + (m:ℤ)*t
  have hf (t : ℤ) : ((f t : ℤ) : ZMod m) = a := by
    simp only [f,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero,hv]
  apply Equiv.ofBijective (fun t => ⟨f t,hf t⟩)
  constructor
  · intro t z e
    have h := congrArg Subtype.val e
    change v+(m:ℤ)*t=v+(m:ℤ)*z at h
    exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:ℤ)≠0) (add_left_cancel h)
  · rintro ⟨z,hz⟩
    obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v z m).mp (hv.trans hz.symm)
    exact ⟨t,Subtype.ext (by change v+(m:ℤ)*t=z; omega)⟩

def total (s : ℝ) := ∑' z : ℤ, gaussian s z
def part (s : ℝ) {m : ℕ} (a : ZMod m) := ∑' z : {z : ℤ // (z : ZMod m)=a}, gaussian s z.1
def probability (s : ℝ) {m : ℕ} (a : ZMod m) := part s a / total s

theorem residueNormalizer {m : ℕ} (hm : 0<m) (a : ZMod m) {s : ℝ} (hs : 0<s) :
    |part s a / (s/m) - 1| ≤ thetaError (s/m) := by
  let v : ℤ := ZMod.cast a
  have sum := (integersAbove m hm a).tsum_eq (fun z => gaussian s (z.1:ℝ))
  change (∑' t : ℤ, gaussian s ((v+(m:ℤ)*t:ℤ):ℝ))=part s a at sum
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at sum
  rw [← sum]
  simpa only [sub_zero] using progression hs (by exact_mod_cast hm : 0<(m:ℝ)) (v:ℝ) 0

/-- Bounds for the probability of every residue of the ideal scalar draw. -/
theorem residueProbability {m : ℕ} (hm : 0<m) (a : ZMod m) {s : ℝ} (hs : 0<s)
    (he : thetaError (s/m) < 1) :
    let e := thetaError (s/m)
    (1-e)/(1+e) ≤ m * probability s a ∧ m * probability s a ≤ (1+e)/(1-e) := by
  let e := thetaError (s/m)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hs' := div_pos hs hm'
  have ete : thetaError s ≤ e := thetaErrorAntitone hs' ((div_le_self hs.le hm1))
  have ep : 0 ≤ e := thetaErrorNonneg hs'
  have lp : 0 < 1-e := sub_pos.mpr he
  have up : 0 < 1+e := by linarith
  have t := scalarBounds hs 0
  simp only [zero_add] at t
  have denlo : s*(1-e) ≤ total s :=
    (mul_le_mul_of_nonneg_left (by linarith) hs.le).trans t.1
  have denhi : total s ≤ s*(1+e) := t.2.trans (mul_le_mul_of_nonneg_left (by linarith) hs.le)
  have dp : 0 < total s := (mul_pos hs lp).trans_le denlo
  obtain ⟨l,u⟩ := abs_le.mp (residueNormalizer hm a hs)
  have nlo : (1-e) * (s/m) ≤ part s a := (le_div_iff₀ hs').mp (by linarith)
  have nhi : part s a ≤ (1+e)*(s/m) := (div_le_iff₀ hs').mp (by linarith)
  have cancel (z : ℝ) : (m:ℝ)*(z*(s/m))=z*s := by field_simp
  have ml := mul_le_mul_of_nonneg_left nlo hm'.le
  have mu := mul_le_mul_of_nonneg_left nhi hm'.le
  rw [cancel] at ml mu
  change (1-e)/(1+e) ≤ (m:ℝ)*(part s a/total s) ∧ (m:ℝ)*(part s a/total s) ≤ (1+e)/(1-e)
  rw [← mul_div_assoc]
  constructor
  · apply (div_le_div_iff₀ up dp).mpr
    calc
      _ ≤ (1-e)*(s*(1+e)) := mul_le_mul_of_nonneg_left denhi lp.le
      _ = ((1-e)*s)*(1+e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ml up.le
  · apply (div_le_div_iff₀ dp lp).mpr
    calc
      _ ≤ ((1+e)*s)*(1-e) := mul_le_mul_of_nonneg_right mu lp.le
      _ = (1+e)*(s*(1-e)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left denlo up.le

theorem systemProbability {d m : ℕ} (hm : 0<m) (s : ℝ) (hs : 0<s) (he : thetaError (s/m)<1)
    (S : Finset (Fin d → ZMod m)) (index : ℕ) (count : S.card * index=m^d) :
    let e := thetaError (s/m)
    let mass := ∑ c ∈ S, ∏ j, probability s (c j)
    ((1-e)/(1+e))^d ≤ (index:ℝ)*mass ∧ (index:ℝ)*mass ≤ ((1+e)/(1-e))^d := by
  classical
  let e := thetaError (s/m)
  let lo := (1-e)/(1+e)
  let hi := (1+e)/(1-e)
  have e0 : 0 ≤ e := thetaErrorNonneg (div_pos hs (by exact_mod_cast hm))
  have lo0 : 0 ≤ lo := div_nonneg (sub_nonneg.mpr he.le) (by linarith)
  have single := fun a : ZMod m => residueProbability hm a hs he
  let mass := fun c : Fin d → ZMod m => ∏ j, probability s (c j)
  have bound (c : Fin d → ZMod m) : lo^d ≤ (m:ℝ)^d*mass c ∧ (m:ℝ)^d*mass c ≤ hi^d := by
    have iden : (m:ℝ)^d*mass c = ∏ j,(m:ℝ)*probability s (c j) := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mass]
    rw [iden]
    constructor
    · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => lo0) (fun j _ => (single (c j)).1))
    · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => lo0.trans (single (c j)).1) (fun j _ => (single (c j)).2))
  have eq : (S.card:ℝ)*(index:ℝ)=(m:ℝ)^d := by exact_mod_cast count
  have cardpos : 0 < S.card := by
    by_contra hn
    have zz : S.card=0 := by omega
    rw [zz,zero_mul] at count
    exact (pow_ne_zero _ hm.ne') count.symm
  have cp : 0 < (S.card:ℝ) := by exact_mod_cast cardpos
  have low := Finset.sum_le_sum (fun c (_ : c ∈ S) => (bound c).1)
  have upper := Finset.sum_le_sum (fun c (_ : c ∈ S) => (bound c).2)
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← eq,mul_assoc] at low upper
  exact ⟨(mul_le_mul_iff_right₀ cp).mp low,(mul_le_mul_iff_right₀ cp).mp upper⟩

#print axioms residueNormalizer
#print axioms systemProbability
end RootLikelihood
