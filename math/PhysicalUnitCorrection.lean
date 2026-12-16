module

public import SaddleEulerCorrection

@[expose] public section

/-! Astra 6.2. The varying unit-modulus correction, retaining all prime
divisors in the totient denominator, including those above the smoothness bound. -/
noncomputable section
namespace PhysicalUnitCorrection
open Finset Real SaddleFormula SmoothSieveTransfer SaddleEulerCorrection ProgressionSieve
open scoped Classical BigOperators

theorem totientDensity {h : ℕ} (hp : 0<h) : (h.totient:ℝ)/h=density h.primeFactors := by
  have e := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors h)
  push_cast at e
  unfold density
  simp only [one_div]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr (e.trans (mul_comm _ _))

theorem tailProduct (T : Finset ℕ) (z : ℕ) (zp : 0<z) {β : ℝ} (bp : 0<β)
    (pr : ∀p∈T,p.Prime) (above : ∀p∈T,z≤p) :
    signed T β≤1 ∧ 1-signed T β≤(T.card:ℝ)*(z:ℝ)^(-β) := by
  let w (p : ℕ) := 1-(p:ℝ)^(-β)
  have h := productLoss T w (fun p ph => ⟨(SmoothEuler.localPositive (pr p ph) (neg_lt_zero.mpr bp)).le,
    sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩)
  have est : (∑p∈T,(1-w p))≤∑_p∈T,(z:ℝ)^(-β) := by
    apply sum_le_sum;intro p ph;dsimp only [w];rw [sub_sub_cancel]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr zp) (Nat.cast_le.mpr (above p ph)) (neg_nonpos.mpr bp.le)
  exact ⟨h.1,h.2.trans (est.trans_eq (by simp))⟩

theorem relative (h y z : ℕ) (hp : 0<h) (zp : 0<z) (zy : z≤y) {β ρ : ℝ} (rp : 0<ρ)
    (bp : 0<β) (bo : β≤1) (tiny : (1-β)*Real.log z≤1) (tailSize : (h.size:ℝ)/(z:ℝ)≤1/2) :
    |corrected ρ β h y/ρ-1|≤
      4*(1-β)*(Real.log z+Real.log 4)+(h.size:ℝ)*(z:ℝ)^(-β)+2*((h.size:ℝ)/z) := by
  let E := h.primeFactors
  let S := E.filter (·≤z)
  let T := E.filter (fun p => z<p)
  let T' := T.filter (·≤y)
  have all : S∪T=E := by
    ext p;by_cases h : p∈E <;> by_cases hh : p≤z <;> simp [S,T,h,hh,lt_of_not_ge,not_lt_of_ge]
  have small : S∪T'=smallUnit h y := by
    ext p;simp only [S,T',T,E,smallUnit,mem_union,mem_filter]
    constructor
    · rintro (⟨ph,le⟩|⟨⟨ph,_⟩,le⟩)
      · exact ⟨ph,le.trans zy⟩
      · exact ⟨ph,le⟩
    · rintro ⟨ph,py⟩;by_cases le : p≤z
      · exact Or.inl ⟨ph,le⟩
      · exact Or.inr ⟨⟨ph,lt_of_not_ge le⟩,py⟩
  have dis : Disjoint S T := disjoint_left.mpr (fun p hs ht => by
    have lo : z<p := (mem_filter.mp ht).2
    exact (not_le_of_gt lo) (mem_filter.mp hs).2)
  have dis' : Disjoint S T' := dis.mono_right (filter_subset _ _)
  have pr (p) (ph : p∈E) := Nat.prime_of_mem_primeFactors ph
  have sp (p) (ph : p∈S) := pr p (mem_filter.mp ph).1
  have tp (p) (ph : p∈T) := pr p (mem_filter.mp ph).1
  have tp' (p) (ph : p∈T') := tp p (mem_filter.mp ph).1
  have tab (p) (h : p∈T) := (mem_filter.mp h).2.le
  have tsize : (T.card:ℝ)≤h.size := by exact_mod_cast (card_le_card (filter_subset _ _)).trans (TotientLoss.primeCount h hp).le
  have smaller : (T'.card:ℝ)≤h.size := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans tsize
  let A := (h.size:ℝ)*(z:ℝ)^(-β)
  let B := (h.size:ℝ)/(z:ℝ)
  let η := 4*(1-β)*(Real.log z+Real.log 4)
  let s := signed S β/density S
  let a := signed T' β
  let b := density T
  have hS := correction z zp S (fun p ph => Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (mem_filter.mp ph).2,sp p ph⟩) bp bo tiny
  have sPos : 0<s := div_pos (signedPos _ sp bp) (PatternFrequency.densityPositive _ sp)
  have ha := tailProduct T' z zp bp tp' (fun p ph => tab p (mem_filter.mp ph).1)
  have hz : 0≤(z:ℝ)^(-β) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have aLoss : 1-a≤A := ha.2.trans (mul_le_mul_of_nonneg_right smaller hz)
  have hb := tailProduct T z zp (β:=1) zero_lt_one tp tab
  have bEq : signed T 1=b := by simp only [signed,b,density,Real.rpow_neg_one,one_div]
  rw [bEq,Real.rpow_neg_one,←div_eq_mul_inv] at hb
  have bLoss : 1-b≤B := hb.2.trans (div_le_div_of_nonneg_right tsize (Nat.cast_nonneg _))
  have bPos : 0<b := PatternFrequency.densityPositive _ tp
  have aPos : 0<a := signedPos _ tp' bp
  have Bz : 0≤B := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have id : corrected ρ β h y/ρ=s*a/b := by
    rw [corrected,totientDensity hp,←small,show density h.primeFactors=density S*density T by
      change density E=_;rw [←all,density,prod_union dis];rfl]
    rw [signed,prod_union dis'];change _ = (signed S β/density S)*signed T' β/density T
    simp only [signed];rw [←div_div];field_simp [rp.ne',(PatternFrequency.densityPositive _ sp).ne',bPos.ne'] <;> ring
  change B≤1/2 at tailSize
  have bHalf : 1/2≤b := by linarith only [bLoss,tailSize]
  have uTop : s*a≤1 := (mul_le_mul_of_nonneg_left ha.1 sPos.le).trans ((mul_one _).le.trans hS.1)
  have uLow : 1-s*a≤η+A := by
    have bound := mul_le_of_le_one_left (sub_nonneg.mpr ha.1) hS.1
    change s*(1-a)≤1-a at bound
    have sLoss : 1-s≤η := hS.2
    linarith only [bound,sLoss,aLoss,show s*(1-a)=s-s*a by ring]
  have relLow : s*a≤s*a/b := (le_div_iff₀ bPos).mpr (mul_le_of_le_one_right (mul_nonneg sPos.le aPos.le) hb.1)
  have relHigh : s*a/b≤1+2*B := by
    apply (div_le_iff₀ bPos).mpr
    have add := mul_le_mul_of_nonneg_left bHalf (show 0≤2*B by positivity)
    linarith only [uTop,bLoss,add,show (1+2*B)*b=b+2*B*b by ring]
  have Az : 0≤A := mul_nonneg (Nat.cast_nonneg _) hz
  have ηz : 0≤η := (sub_nonneg.mpr hS.1).trans hS.2
  rw [id,abs_le]
  change -(η+A+2*B)≤s*a/b-1 ∧ s*a/b-1≤η+A+2*B
  constructor <;> linarith only [relLow,relHigh,uLow,Az,ηz,Bz]

end PhysicalUnitCorrection
#print axioms PhysicalUnitCorrection.relative
