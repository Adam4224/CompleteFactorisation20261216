module

public import MainInternalChildLoop
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The verified quotient norm bounds the number of actual
child calls, including attempts whose parent candidate is later discarded. -/
noncomputable section
namespace MainInternalChildLoop
open Finset BigOperators
open scoped Classical

theorem normHeight {N d M : ℕ} (F : FieldIncidences.Form d) (v : FieldIncidences.Point)
    (degree : d+1≤N) (height : M^d≤N) (a : v.1≤M) (b : v.2≤M)
    (coeff : ∀i,(F i).natAbs≤N) : FieldIncidences.norm F v≤N^3 := by
  unfold FieldIncidences.norm FieldIncidences.evaluation ProjectiveRoots.homogeneous
  refine (Int.natAbs_sum_le univ _).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have each (i : Fin (d+1)) : (F i).natAbs*v.1^i.val*v.2^(d-i.val)≤N*N := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul (coeff i)
    have up := Nat.mul_le_mul (Nat.pow_le_pow_left a i.val) (Nat.pow_le_pow_left b (d-i.val))
    refine up.trans ?_
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    exact height
  refine (sum_le_sum (s:=univ) (fun i _=>each i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  exact (Nat.mul_le_mul_right (N*N) degree).trans_eq (by ring)

theorem orderedWorkBound {N base Y x : ℕ} {bad : ℤ} {fs : SmallPart.Factors}
    (baseLarge : 7≤base) (height : x≤N^3) (checked : FifthPrintedGateWiring.accepts Y x fs) :
    (ordered base bad fs).length≤N.size := by
  let S := labels base bad fs
  have each (q : ℕ) (hq : q∈S) : 8≤q ∧ q∈x.primeFactors := by
    have inOrder : q∈ordered base bad fs := (Finset.mem_sort (α:=ℕ) (·≤·)).mpr hq
    obtain ⟨above,_,k,entry⟩:=orderedEntry inOrder
    obtain ⟨pr,_,pos⟩:=checked.2.1 (q,k) entry
    have dna : q∣x := checked.2.2 ▸ MainTopChildWitness.entryDivides entry pos
    exact ⟨by omega,Nat.mem_primeFactors.mpr ⟨pr,dna,checked.1.ne'⟩⟩
  have prodDvd : (∏q∈S,q)∣x :=
    (prod_dvd_prod_of_subset S x.primeFactors id (fun q hq=>(each q hq).2)).trans (Nat.prod_primeFactors_dvd x)
  have lo : 8^S.card≤∏q∈S,q := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _=>by decide) (fun q hq=>(each q hq).1)
  have up : x≤(2^N.size)^3 := height.trans (Nat.pow_le_pow_left (Nat.lt_size_self N).le 3)
  have all := lo.trans ((Nat.le_of_dvd checked.1 prodDvd).trans up)
  rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul] at all
  have w := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp all
  rw [ordered,Finset.length_sort]
  change S.card≤N.size
  omega

theorem orderedAtPoint {N d M base Y p : ℕ} (F : FieldIncidences.Form d) (v : FieldIncidences.Point)
    {bad : ℤ} {fs : SmallPart.Factors} (baseLarge : 7≤base)
    (degree : d+1≤N) (height : M^d≤N) (a : v.1≤M) (b : v.2≤M)
    (coeff : ∀i,(F i).natAbs≤N) (checked : FifthPrintedGateWiring.accepts Y (FieldIncidences.norm F v/p) fs) :
    (ordered base bad fs).length≤N.size :=
  orderedWorkBound baseLarge ((Nat.div_le_self _ _).trans (normHeight F v degree height a b coeff)) checked

end MainInternalChildLoop
#print axioms MainInternalChildLoop.orderedWorkBound
#print axioms MainInternalChildLoop.normHeight
#print axioms MainInternalChildLoop.orderedAtPoint
