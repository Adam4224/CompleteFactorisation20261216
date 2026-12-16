module

public import LateInputSeeds
public import PhysicalBinarySeedFast
import all FifthOwnSeparated

@[expose] public section

/-! Arithmetic choices for the reached main and auxiliary base forms.
The complete digit chain uses exact integer quotients and the binary
correction is one division by a monic linear polynomial. -/
noncomputable section
namespace RoughDeterministicSeeds
open Polynomial Finset Filter FifthIncoming FifthIncomingPublic FifthSourcePairCase FifthWindowCase
open scoped Classical Polynomial Topology
open private correctedAnchor univariate univariateCoeff univariateDegree binaryOne from FifthOwnSeparated

def centeredDigit (Q r j : ℕ) (z : ℤ) : ℤ :=
  ((z : ZMod Q) * ((r : ZMod Q)^j)⁻¹).valMinAbs

def residual (Q r j : ℕ) (z : ℤ) : ℤ :=
  (z-centeredDigit Q r j z*(r:ℤ)^j)/(Q:ℤ)

theorem centeredStep (Q r j : ℕ) [Fact Q.Prime] (r0 : (r:ZMod Q)≠0) (z : ℤ) :
    residual Q r j z*(Q:ℤ)+centeredDigit Q r j z*(r:ℤ)^j=z ∧
    |(centeredDigit Q r j z:ℝ)|≤(Q:ℝ)/2 := by
  let u : ZMod Q := (z:ZMod Q)*((r:ZMod Q)^j)⁻¹
  let a := u.valMinAbs
  have zg : ((z-a*(r:ℤ)^j:ℤ):ZMod Q)=0 := by
    push_cast
    rw [ZMod.coe_valMinAbs,mul_assoc,
      ZMod.inv_mul_of_unit _ (isUnit_iff_ne_zero.mpr (pow_ne_zero j r0)),mul_one,sub_self]
  have div : (Q:ℤ)∣z-a*(r:ℤ)^j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zg
  have eq := Int.ediv_mul_cancel div
  have lo : -(Q:ℝ)<(a:ℝ)*2 := by exact_mod_cast u.valMinAbs_mem_Ioc.1
  have hi : (a:ℝ)*2≤(Q:ℝ) := by exact_mod_cast u.valMinAbs_mem_Ioc.2
  change (z-a*(r:ℤ)^j)/(Q:ℤ)*(Q:ℤ)+a*(r:ℤ)^j=z ∧ |(a:ℝ)|≤(Q:ℝ)/2
  rw [eq]
  exact ⟨by ring,abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩⟩

def digits (Q r : ℕ) : ℕ → ℤ → (ℕ→ℤ) × (ℕ→ℤ)
  | 0,z => (fun _=>z,fun _=>z)
  | d+1,z =>
      let next := digits Q r d (residual Q r (d+1) z)
      (fun j=>if j=d+1 then centeredDigit Q r (d+1) z else next.1 j,
       fun j=>if j=d+1 then z else next.2 j)

theorem digits_valid (Q r : ℕ) [Fact Q.Prime] (r0 : (r:ZMod Q)≠0) (d : ℕ) (z : ℤ) :
    let c := (digits Q r d z).1
    let R := (digits Q r d z).2
    R 0=c 0 ∧ R d=z ∧ (∀ j<d,R j*(Q:ℤ)+c (j+1)*(r:ℤ)^(j+1)=R (j+1)) ∧
      (∀ j : ℕ,0<j → j≤d → |(c j:ℝ)|≤(Q:ℝ)/2) := by
  induction d generalizing z with
  | zero => exact ⟨rfl,rfl,by omega,by omega⟩
  | succ d ih =>
    let w := residual Q r (d+1) z
    let a := centeredDigit Q r (d+1) z
    obtain ⟨eq,ha⟩ := centeredStep Q r (d+1) r0 z
    obtain ⟨c0,rd,chain,bounds⟩ := ih w
    let c := (digits Q r d w).1
    let R := (digits Q r d w).2
    let c' (j : ℕ) := if j=d+1 then a else c j
    let R' (j : ℕ) := if j=d+1 then z else R j
    change R' 0=c' 0 ∧ R' (d+1)=z ∧
      (∀ j<d+1,R' j*(Q:ℤ)+c' (j+1)*(r:ℤ)^(j+1)=R' (j+1)) ∧
      (∀ j : ℕ,0<j → j≤d+1 → |(c' j:ℝ)|≤(Q:ℝ)/2)
    refine ⟨?_,by simp [R'],?_,?_⟩
    · simpa [c',R',c,R] using c0
    · intro j hj
      by_cases jm : j=d
      · subst j
        simpa [c',R',c,R,rd,w,a,show d≠d+1 by omega] using eq
      · have jlt : j<d := by omega
        simpa [c',R',c,R,jlt.ne,show j≠d+1 by omega,show j+1≠d+1 by omega] using chain j jlt
    · intro j jp hj
      by_cases top : j=d+1
      · simpa [c',top,a] using ha
      · simpa [c',c,top] using bounds j jp (by omega)

def correction (d r : ℕ) (c : ℕ→ℤ) (B : (ZMod 2)[X]) : (ZMod 2)[X] :=
  (B-baseForm 2 (fun j : Fin (d+1) => c j)) /ₘ (X-C (r:ZMod 2))

def correctionDigit (d r : ℕ) (c : ℕ→ℤ) (B : (ZMod 2)[X]) (j : ℕ) : ℤ :=
  ((correction d r c B).coeff j).val

def form (N n Q r : ℕ) (B : (ZMod 2)[X]) : FieldIncidences.Form (n+2) :=
  let c := (digits Q r (n+2) N).1
  fixed n Q r c (correctionDigit (n+2) r c B)

theorem form_valid (n Q r N : ℕ) [Fact Q.Prime] (rp : 0<r) (rq : r<Q) (qo : Odd Q)
    (No : Odd N) (B : (ZMod 2)[X]) (bi : Irreducible B) (Bd : B.natDegree=n+2) :
    let c := (digits Q r (n+2) N).1
    let e := correctionDigit (n+2) r c B
    FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
    (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧
    (∀ j,0≤e j ∧ e j≤1) ∧
    FieldIncidences.evaluation (fixed n Q r c e) (r,Q)=N ∧
    baseForm 2 (fixed n Q r c e)=B := by
  intro c e
  have r0 : (r:ZMod Q)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt rp rq) ((ZMod.natCast_eq_zero_iff r Q).mp h)
  let R := (digits Q r (n+2) N).2
  have valid : R 0=c 0 ∧ R (n+2)=N ∧
      (∀ j<n+2,R j*(Q:ℤ)+c (j+1)*(r:ℤ)^(j+1)=R (j+1)) ∧
      (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) :=
    digits_valid Q r r0 (n+2) N
  obtain ⟨c0,rd,chain,bounds⟩ := valid
  have anchor := FifthBaseCenter.anchorFromDigits c R (n+2) r Q N c0 rd chain
  have hQ := ZMod.natCast_eq_one_iff_odd.mpr qo
  have hN := ZMod.natCast_eq_one_iff_odd.mpr No
  have cAt : (univariate (n+2) c).eval (r:ZMod 2)=1 := by
    have obs : ∑ j : Fin (n+2+1),c j*(r:ℤ)^(j:ℕ)*(Q:ℤ)^(n+2-j.val)=(N:ℤ) :=
      (Fin.sum_univ_eq_sum_range (fun j=>c j*(r:ℤ)^j*(Q:ℤ)^(n+2-j)) _).trans anchor
    have h := @baseAnchor (n+2) 2 ⟨Nat.prime_two⟩ (fun j=>c j) r Q N (by rw [hQ]; decide) obs
    simpa [univariate,hQ,hN] using h
  let D := B-univariate (n+2) c
  let E := correction (n+2) r c B
  have monic : (X-C (r:ZMod 2)).Monic := monic_X_sub_C _
  have divisible : X-C (r:ZMod 2)∣D := Polynomial.dvd_iff_isRoot.mpr (by
    change (B-univariate (n+2) c).eval (r:ZMod 2)=0
    rw [eval_sub,binaryOne bi (by omega),cAt,sub_self])
  have rem := (modByMonic_eq_zero_iff_dvd monic).mpr divisible
  have hE : D=(X-C (r:ZMod 2))*E := by
    have eq := modByMonic_add_div D (X-C (r:ZMod 2))
    rw [rem,zero_add] at eq
    exact eq.symm
  have Ed : E.natDegree<n+2 := by
    by_cases E0 : E=0
    · simp [E0]
    have top := natDegree_mul (X_sub_C_ne_zero (r:ZMod 2)) E0
    rw [←hE,natDegree_X_sub_C] at top
    have bound : D.natDegree≤n+2 :=
      (natDegree_sub_le_of_le Bd.le (univariateDegree _ _)).trans (max_le le_rfl le_rfl)
    omega
  have eCast (j : ℕ) : (e j:ZMod 2)=E.coeff j := by
    change (↑(((E.coeff j).val:ℕ):ℤ):ZMod 2)=E.coeff j
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have bits (j : ℕ) : 0≤e j ∧ e j≤1 := by
    have small := ZMod.val_lt (E.coeff j)
    have h : (E.coeff j).val≤1 := by omega
    exact ⟨Int.natCast_nonneg _,by change (↑(E.coeff j).val:ℤ)≤1; exact_mod_cast h⟩
  have etop : e (n+2)=0 := by
    change ((E.coeff (n+2)).val:ℤ)=0
    simp [coeff_eq_zero_of_natDegree_lt Ed]
  have corrected := correctedAnchor Q r (n+2) c R e N c0 rd chain etop
  have evaluation : FieldIncidences.evaluation (fixed n Q r c e) (r,Q)=(N:ℤ) :=
    (FifthSourcePairCase.evaluate n Q r c e (r,Q)).trans corrected
  have identity : B=univariate (n+2) c+(X-C (r:ZMod 2))*E := by
    change B-univariate (n+2) c=(X-C (r:ZMod 2))*E at hE
    linear_combination hE
  refine ⟨anchor,bounds,bits,evaluation,?_⟩
  change univariate (n+2) (FifthBaseCenter.corrected Q r c e)=B
  apply Polynomial.ext
  intro j
  by_cases hj : j≤n+2
  · rw [univariateCoeff,if_pos hj,identity,coeff_add,sub_mul,coeff_sub,coeff_C_mul,univariateCoeff,if_pos hj]
    cases j with
    | zero => simp [FifthBaseCenter.corrected,eCast,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
    | succ j =>
      simp only [FifthBaseCenter.corrected,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,
        Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,hQ,one_mul,coeff_X_mul,eCast]
      ring
  · rw [univariateCoeff,if_neg hj,coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree<j)]

def base (N n M : ℕ) (fit : 4≤M) (odd : Odd N) (B : (ZMod 2)[X]) (bi : Irreducible B)
    (bd : B.natDegree=n+2) : BaseFamily N n M B where
  c Q r := (digits Q r (n+2) N).1
  e Q r := correctionDigit (n+2) r (digits Q r (n+2) N).1 B
  valid := by
    intro Q hQ r hr
    have p := fieldPrimeData hQ
    letI : Fact Q.Prime := ⟨p.1⟩
    have lo : 2<Q := by omega
    have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
    exact form_valid n Q r N rp (offsetLt hQ hr) (p.1.odd_of_ne_two lo.ne') odd B bi bd

theorem live {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → ¬N.Prime →
    (¬∃ b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    ∃ i : LateInputSeeds.Instance k N,
      PhysicalBinarySeedFast.searchFast (i.n+2)=some i.main.binary ∧
      PhysicalBinarySeedFast.searchFast (i.m+2)=some i.aux.binary ∧
      (∀ Q r,i.main.base.form Q r=form N i.n Q r i.main.binary) ∧
      (∀ Q r,i.aux.base.form Q r=form N i.m Q r i.aux.binary) := by
  have lt' : 12≤k := by omega
  have auxTop := AuxiliaryFieldGeometry.heightTop (LateAuxiliarySchedule.du k)
    (LateAuxiliaryDensity.scalePos lt' (LateAuxiliarySchedule.first k)).2.1
  have mainTop := FifthOwnRationalPopulation.fieldAndWidthTop.1
  filter_upwards [LateInputSeeds.live late rh,mainTop.eventually_ge_atTop 4,
    auxTop.eventually_ge_atTop 4] with N found mf af
  intro gt cop odd composite power
  obtain ⟨i⟩ := found gt cop odd composite power
  have odd' : Odd (i.u*i.v) := i.prod.symm ▸ odd
  have mf' : 4≤FifthIncomingNormalization.M (i.u*i.v) := i.prod.symm ▸ mf
  have af' : 4≤LateAuxiliarySchedule.fieldHeight k (i.u*i.v) := i.prod.symm ▸ af
  let main := {i.main with base := base _ _ _ mf' odd' i.main.binary i.main.irreducible i.main.degree}
  let aux := {i.aux with base := base _ _ _ af' odd' i.aux.binary i.aux.irreducible i.aux.degree}
  let j : LateInputSeeds.Instance k N :=
    ⟨i.u,i.v,i.prod,i.hu,i.hv,i.nz,i.cop,i.n,i.m,i.dn,i.dm,main,aux,
      i.mainFound,i.auxFound,i.large,i.env,i.pool⟩
  refine ⟨j,?_,?_,?_,?_⟩
  · rw [PhysicalBinarySeedFast.sameSeed]; exact i.mainFound
  · rw [PhysicalBinarySeedFast.sameSeed]; exact i.auxFound
  · intro Q r
    change form (i.u*i.v) i.n Q r i.main.binary=form N i.n Q r i.main.binary
    exact congrArg (fun input=>form input i.n Q r i.main.binary) i.prod
  · intro Q r
    change form (i.u*i.v) i.m Q r i.aux.binary=form N i.m Q r i.aux.binary
    exact congrArg (fun input=>form input i.m Q r i.aux.binary) i.prod

end RoughDeterministicSeeds

set_option linter.hashCommand false in
#print axioms RoughDeterministicSeeds.form_valid
set_option linter.hashCommand false in
#print axioms RoughDeterministicSeeds.live
