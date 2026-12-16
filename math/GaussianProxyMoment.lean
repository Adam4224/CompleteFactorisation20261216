module

public import GaussianContent
public import OriginalFieldLaw

@[expose] public section

/-! Astra 6.2. A large small-prime score, the low-value strip, and the
outer tail are measured on the same physical progression. The moment
order can grow. -/
noncomputable section
namespace GaussianProxyMoment
open Finset FiniteExpectation GaussianContent GaussianSlice GaussianFibres
open scoped BigOperators Classical

theorem windowCard {T h a c R : ℝ} (hp : 0<h) (tp : 0<T) (rz : 0≤R) :
    ((window T h a c R).card:ℝ)≤1+2*R*T/h := by
  let l := ⌈(c-R*T-a)/h⌉
  let u := ⌊(c+R*T-a)/h⌋
  have z : 0≤1+2*R*T/h := by positivity
  rw [window,Int.card_Icc]
  change (((u+1-l).toNat:ℕ):ℝ)≤_
  by_cases order : 0≤u+1-l
  · have cast : (((u+1-l).toNat:ℕ):ℝ)=((u+1-l:ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg order
    rw [cast];push_cast
    have hi : (u:ℝ)≤(c+R*T-a)/h := Int.floor_le _
    have lo : (c-R*T-a)/h≤(l:ℝ) := Int.le_ceil _
    calc
      _ ≤ (c+R*T-a)/h+1-(c-R*T-a)/h := by linarith only [hi,lo]
      _ = _ := by ring
  · rw [Int.toNat_of_nonpos (le_of_not_ge order),Nat.cast_zero];exact z

theorem probMono (a : ℤ) (h : ℕ) (T c : ℝ) {A B : Set ℤ} (hs : A⊆B)
    (ws : Summable (w a h T c)) : prob a h T c A≤prob a h T c B := by
  let v := w a h T c
  have per (i) : A.indicator v i≤B.indicator v i := by
    by_cases left : i∈A
    · simp only [Set.indicator_of_mem left,Set.indicator_of_mem (hs left),le_refl]
    · rw [Set.indicator_of_notMem left];by_cases right : i∈B
      · rw [Set.indicator_of_mem right];exact (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem right]
  unfold prob;rw [_root_.tsum_subtype,_root_.tsum_subtype]
  exact div_le_div_of_nonneg_right ((ws.indicator A).tsum_le_tsum per (ws.indicator B))
    (tsum_nonneg (fun _ => (Real.exp_pos _).le))

def low (a : ℤ) (h : ℕ) (x : ℝ) : Set ℤ := {i | |((value a h i:ℤ):ℝ)|≤x}
def high (a : ℤ) (h : ℕ) (x : ℝ) : Set ℤ := {i | x < |((value a h i:ℤ):ℝ)|}

theorem strip (a : ℤ) (h : ℕ) (hp : 0<h) (T c x : ℝ) (tp : 0<T) (xz : 0≤x)
    (flat : thetaError (T/h)≤1/2) : prob a h T c (low a h x)≤2*((h:ℝ)/T+2*x/T) := by
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  let L := window 1 (h:ℝ) a 0 x
  have tape : low a h x=(L:Set ℤ) := by
    ext i
    change |((value a h i:ℤ):ℝ)|≤x ↔ i∈window 1 (h:ℝ) (a:ℝ) 0 x
    rw [windowIff hr];simp only [value,pos,Int.cast_add,Int.cast_mul,Int.cast_natCast,sub_zero,mul_one]
  have den := (scaleBounds tp hr (a:ℝ) c flat).2.1
  have dp := (half_pos (div_pos tp hr)).trans_le den
  have hi (i : ℤ) (_ : i∈L) : w a h T c i≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
  have card := windowCard (T := 1) (a := (a:ℝ)) (c := 0) hr (by norm_num) xz
  simp only [mul_one] at card
  have finite : (∑'i : (L:Set ℤ),w a h T c i.1)=∑i∈L,w a h T c i := Finset.tsum_subtype L (w a h T c)
  rw [prob,tape,finite]
  apply (div_le_iff₀ dp).mpr
  apply (sum_le_sum hi).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply card.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left den (show 0≤2*((h:ℝ)/T+2*x/T) by positivity))
  apply le_of_eq;field_simp [hr.ne',tp.ne']

theorem outer (a : ℤ) (h : ℕ) (hp : 0<h) (T c R X : ℝ) (tp : 0<T) (rz : 0≤R)
    (flat : thetaError (T/h)≤1/2) (large : |c|+R*T≤X) :
    prob a h T c (high a h X)≤8*tail R := by
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  let m : GaussianPair.Mesh := ⟨T,h,a,tp,hr,flat⟩
  let W := m.central c R
  have sub : high a h X⊆(W:Set ℤ)ᶜ := by
    intro i hi inside
    have window := (windowIff hr i).mp inside
    change |pos (a:ℝ) (h:ℝ) i-c|≤R*T at window
    have tri := abs_add_le (pos (a:ℝ) (h:ℝ) i-c) c
    rw [sub_add_cancel] at tri
    have v : ((value a h i:ℤ):ℝ)=pos a h i := by simp [value,pos]
    change X < |((value a h i:ℤ):ℝ)| at hi
    rw [v] at hi
    linarith only [hi,tri,window,large]
  have den := (m.bounds c).2.1
  have norm := (half_pos m.scale_pos).trans_le den
  apply (probMono a h T c sub (m.bounds c).1).trans
  rw [prob,_root_.tsum_subtype]
  apply (div_le_iff₀ norm).mpr
  have eq (i : ℤ) : ((W:Set ℤ)ᶜ).indicator (w a h T c) i=m.w c i*m.outside c R i := by
    by_cases hi : i∈W <;> simp [Set.indicator,W,GaussianPair.Mesh.outside] at hi ⊢ <;> simp [hi];rfl
  simp_rw [eq]
  apply (m.outsideBound c R rz).2.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left den (show 0≤8*tail R by exact mul_nonneg (by norm_num) (Real.exp_pos _).le))
  apply le_of_eq;ring

def abnormal (a : ℤ) (h z U : ℕ) (x X : ℝ) : Set ℤ :=
  {i | U<(value a h i).natAbs.gcd (DeterminantExceptions.modulus z h)} ∪ low a h x ∪ high a h X

theorem unionTwo (a : ℤ) (h : ℕ) (T c : ℝ) (P Q : Set ℤ) (ws : Summable (w a h T c)) :
    prob a h T c (P∪Q)≤prob a h T c P+prob a h T c Q := by
  let v := w a h T c
  have cap (i) : (P∪Q).indicator v i≤P.indicator v i+Q.indicator v i := by
    have nz : 0≤v i := (Real.exp_pos _).le
    by_cases p : i∈P <;> by_cases q : i∈Q <;> simp [Set.indicator,p,q,nz]
  have bd := (ws.indicator _).tsum_le_tsum cap ((ws.indicator P).add (ws.indicator Q))
  rw [(ws.indicator P).tsum_add (ws.indicator Q)] at bd
  simp only [prob,_root_.tsum_subtype,←add_div]
  exact div_le_div_of_nonneg_right bd (tsum_nonneg (fun _ => (Real.exp_pos _).le))

theorem badMass (a : ℤ) (h z U : ℕ) (hp : 0<h) (up : 0<U) (T c R x X : ℝ)
    (tp : 0<T) (rz : 0≤R) (xz : 0≤x) (flat : thetaError (T/h)≤1/2) (large : |c|+R*T≤X)
    {t : ℝ} (tpos : 0<t) (t1 : t<1) :
    prob a h T c (abnormal a h z U x X)≤
      (4*((U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)+2*((U:ℝ)*z)*((h:ℝ)/T))+
      2*((h:ℝ)/T+2*x/T))+8*tail R := by
  have ws := (scaleBounds tp (Nat.cast_pos.mpr hp) (a:ℝ) c flat).1
  apply (unionTwo a h T c _ _ ws).trans
  apply add_le_add _ (outer a h hp T c R X tp rz flat large)
  exact (unionTwo a h T c _ _ ws).trans (add_le_add (scoreTail a h z U hp up T c tp flat tpos t1)
    (strip a h hp T c x tp xz flat))

theorem moment {Ω : Type*} (p : Law Ω) (A : Ω→Prop) (V : Ω→ℝ) (n : ℕ) {δ K η : ℝ}
    (dz : 0≤δ) (kz : 0≤K) (good : ∀i∈p.support,¬A i → |V i-1|≤δ)
    (cap : ∀i∈p.support,0≤V i ∧ V i≤K) (bad : p.prob A≤η) :
    p.mean (fun i => |V i-1|^n)≤δ^n+(1+K)^n*η := by
  have per (i) (hi : i∈p.support) :
      |V i-1|^n≤δ^n+(1+K)^n*(if A i then 1 else 0) := by
    by_cases a : A i
    · rw [if_pos a,mul_one]
      have b := abs_le.mpr (show -(1+K)≤V i-1 ∧ V i-1≤1+K from
        ⟨by linarith only [(cap i hi).1,kz],by linarith only [(cap i hi).2]⟩)
      exact (pow_le_pow_left₀ (abs_nonneg _) b n).trans (le_add_of_nonneg_left (pow_nonneg dz _))
    · rw [if_neg a,mul_zero,add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) (good i hi a) n
  have res := p.mono per
  rw [p.mean_add,p.mean_const,p.mean_scale] at res
  apply res.trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left bad (pow_nonneg (by linarith only [kz]) n)) _

end GaussianProxyMoment
#print axioms GaussianProxyMoment.badMass
#print axioms GaussianProxyMoment.moment
