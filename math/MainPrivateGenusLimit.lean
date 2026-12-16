module

public import KalaiClassLaw
public import MainRoutedSchedule
public import Mathlib.Data.List.Sublists

@[expose] public section

/-! Astra 6.2. The square-map kernel in the actual private quadratic order. -/
noncomputable section
namespace MainPrivateGenusLimit
open KalaiAcceptedIdeal KalaiClassLaw Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (workScale rootScale mainRanges workTop timeTop rootIdentity)
open scoped Classical nonZeroDivisors Topology BigOperators

set_option maxHeartbeats 3200000

def reflected {D : ℤ} (x : Accepted D) (hc : 2*x.r < (x.a:ℤ))
    (hd : (x.a:ℤ)<x.c) : Accepted D where
  a := x.a
  r := -x.r
  c := x.c
  positive := x.positive
  lower := by linarith only [hc]
  upper := by linarith only [x.lower]
  equation := by simpa only [neg_sq] using x.equation
  reduced := hd.le
  boundary := fun h => False.elim (hd.ne h)
  primitive := by simpa only [mul_neg,Int.natAbs_neg] using x.primitive

private theorem reflectedIdeal {D : ℤ} (x : Accepted D) (hc : 2*x.r < (x.a:ℤ))
    (hd : (x.a:ℤ)<x.c) : (reflected x hc hd).ideal = PrivateIdealNorm.conjugate x.ideal := by
  change QuadraticIdeals.repr D x.a (-x.r) = PrivateIdealNorm.conjugate (QuadraticIdeals.repr D x.a x.r)
  rw [PrivateIdealNorm.actualConjugate]
  unfold QuadraticIdeals.repr QuadraticIdeals.conjugate
  have h : star (QuadraticIdeals.shift D x.r) = -QuadraticIdeals.shift D (-x.r) := by
    apply Zsqrtd.ext
    · change x.r = -(-x.r)
      rw [neg_neg]
    · rfl
  rw [h,Ideal.span_singleton_neg]

theorem reflectedClass {D : ℤ} [IsDomain (Zsqrtd D)] (x : Accepted D)
    (hc : 2*x.r < (x.a:ℤ)) (hd : (x.a:ℤ)<x.c) :
    x.classOf * (reflected x hc hd).classOf = 1 := by
  let R := Zsqrtd D
  let F := FractionalIdeal R⁰ (FractionRing R)
  let y := reflected x hc hd
  let a : R := x.a
  have a0 : a ≠ 0 := Nat.cast_ne_zero.mpr x.positive.ne'
  have h0 : algebraMap R (FractionRing R) a ≠ 0 := fun q => a0
    ((IsFractionRing.injective R (FractionRing R)) (q.trans (map_zero _).symm))
  let z := Units.mk0 (algebraMap R (FractionRing R) a) h0
  have h : x.ideal*y.ideal = (Ideal.span {a} : Ideal R) := by
    rw [show y.ideal=PrivateIdealNorm.conjugate x.ideal from reflectedIdeal x hc hd]
    simpa only [PrivateIdealNorm.witness,Int.cast_natCast,a] using x.norm_witness
  have u : x.unitIdeal*y.unitIdeal = toPrincipalIdeal R (FractionRing R) z := by
    apply Units.ext
    rw [Units.val_mul,x.integral_eq,y.integral_eq,←FractionalIdeal.coeIdeal_mul,h,
      coe_toPrincipalIdeal,FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have q : ClassGroup.mk _ (1:Fˣ) = ClassGroup.mk _ (x.unitIdeal*y.unitIdeal) :=
    ClassGroup.mk_eq_mk.mpr ⟨z,(one_mul _).trans u.symm⟩
  simpa only [map_one,map_mul,Accepted.classOf,y] using q.symm

theorem ambiguous {D : ℤ} [IsDomain (Zsqrtd D)] (hD : D≤0) (x : Accepted D)
    (sq : x.classOf^2=1) : x.r=0 ∨ 2*x.r=(x.a:ℤ) ∨ (x.a:ℤ)=x.c := by
  by_cases hc : 2*x.r=(x.a:ℤ)
  · exact Or.inr (Or.inl hc)
  by_cases hd : (x.a:ℤ)=x.c
  · exact Or.inr (Or.inr hd)
  let y := reflected x (lt_of_le_of_ne x.upper hc) (lt_of_le_of_ne x.reduced hd)
  have mul : x.classOf*y.classOf=1 := reflectedClass x _ _
  have hx : x.classOf=y.classOf := mul_left_cancel ((by simpa only [pow_two] using sq :
    x.classOf*x.classOf=1).trans mul.symm)
  have form : x=y := KalaiClassDistinct.class_injective hD hx
  have r : x.r=-x.r := congrArg Accepted.r form
  exact Or.inl (by omega)

abbrev SquareForms (N : ℕ) [IsDomain (Zsqrtd (disc N))] :=
  {x : Reduced N // x.classOf^2=1}

abbrev SquareClasses (N : ℕ) [IsDomain (Zsqrtd (disc N))] :=
  {g : ClassGroup (Zsqrtd (disc N)) // g^2=1}

private def classesEquiv {N : ℕ} [IsDomain (Zsqrtd (disc N))] (hn : 0<N) :
    SquareForms N ≃ SquareClasses N := by
  have hD : disc N<0 := by unfold disc; omega
  let e := KalaiClassSurjectivity.reduced_classes hD
  exact e.subtypeEquiv (fun _ => Iff.rfl)

private theorem fieldExt {D : ℤ} (x y : Accepted D) (ha : x.a=y.a) (hr : x.r=y.r) : x=y := by
  have hc : x.c=y.c := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr x.positive.ne')
    rw [x.equation,hr,ha,y.equation]
  exact Accepted.ext ha hr hc

private theorem tieProduct {N : ℕ} (x : Reduced N) (ht : (x.a:ℤ)=x.c) :
    ((x.a:ℤ)-x.r)*((x.a:ℤ)+x.r)=3*(N:ℤ) := by
  have h := x.equation
  dsimp only [disc] at h
  rw [←ht] at h
  nlinarith only [h]

private theorem tiePositive {N : ℕ} (x : Reduced N) : 0<(x.a:ℤ)-x.r := by
  linarith only [x.upper,Int.natCast_pos.mpr x.positive]

private def label {N : ℕ} (x : Reduced N) : Fin 3 :=
  if x.r=0 then 0 else if 2*x.r=(x.a:ℤ) then 1 else 2

private def key {N : ℕ} (x : Reduced N) : ℕ :=
  if x.r=0 then x.a else if 2*x.r=(x.a:ℤ) then x.a else ((x.a:ℤ)-x.r).toNat

private theorem keyDvd {N : ℕ} [IsDomain (Zsqrtd (disc N))] (x : SquareForms N) :
    key x.val∣12*N := by
  let a := (x.val.a:ℤ)
  let r := x.val.r
  let c := x.val.c
  have e : a*c=r^2+3*(N:ℤ) := by simpa only [disc,sub_neg_eq_add,a,r,c] using x.val.equation
  by_cases h0 : x.val.r=0
  · rw [key,if_pos h0]
    apply Int.natCast_dvd_natCast.mp
    change a∣12*(N:ℤ)
    exact ⟨4*c,by change r=0 at h0; nlinarith only [e,h0]⟩
  by_cases h1 : 2*x.val.r=(x.val.a:ℤ)
  · rw [key,if_neg h0,if_pos h1]
    apply Int.natCast_dvd_natCast.mp
    change a∣12*(N:ℤ)
    have u : a^2=4*r^2 := by change 2*r=a at h1; rw [←h1]; ring
    exact ⟨4*c-a,by nlinarith only [e,u]⟩
  have d : disc N≤0 := by unfold disc; omega
  have ht := ((ambiguous d x.val x.property).resolve_left h0).resolve_left h1
  rw [key,if_neg h0,if_neg h1]
  apply Int.natCast_dvd_natCast.mp
  push_cast
  rw [Int.toNat_of_nonneg (tiePositive x.val).le]
  exact ⟨4*((x.val.a:ℤ)+x.val.r),by linear_combination -4*tieProduct x.val ht⟩

private def encode {N : ℕ} [IsDomain (Zsqrtd (disc N))] (hn : 0<N) (x : SquareForms N) :
    Fin 3 × (12*N).divisors :=
  (label x.val,⟨key x.val,Nat.mem_divisors.mpr ⟨keyDvd x,mul_ne_zero (by decide) hn.ne'⟩⟩)

private theorem encodeInjective {N : ℕ} [IsDomain (Zsqrtd (disc N))] (hn : 0<N) :
    Function.Injective (encode hn) := by
  intro x y h
  have lab : label x.val=label y.val := congrArg Prod.fst h
  have eq : key x.val=key y.val := congrArg (fun z : Fin 3 × (12*N).divisors => z.2.val) h
  apply Subtype.ext
  by_cases x0 : x.val.r=0
  · have y0 : y.val.r=0 := by
      by_contra! bad
      by_cases h1 : 2*y.val.r=(y.val.a:ℤ)
      · exact (by decide : (0:Fin 3)≠1) (by simpa only [label,if_pos x0,if_neg bad,if_pos h1] using lab)
      · exact (by decide : (0:Fin 3)≠2) (by simpa only [label,if_pos x0,if_neg bad,if_neg h1] using lab)
    exact fieldExt x.val y.val (by simpa only [key,if_pos x0,if_pos y0] using eq) (x0.trans y0.symm)
  have y0 : y.val.r≠0 := by
    intro p
    by_cases h1 : 2*x.val.r=(x.val.a:ℤ)
    · exact (by decide : (1:Fin 3)≠0) (by simpa only [label,if_neg x0,if_pos h1,if_pos p] using lab)
    · exact (by decide : (2:Fin 3)≠0) (by simpa only [label,if_neg x0,if_neg h1,if_pos p] using lab)
  by_cases x1 : 2*x.val.r=(x.val.a:ℤ)
  · have y1 : 2*y.val.r=(y.val.a:ℤ) := by
      by_contra! bad
      exact (by decide : (1:Fin 3)≠2) (by simpa only [label,if_neg x0,if_neg y0,if_pos x1,if_neg bad] using lab)
    have a : x.val.a=y.val.a := by simpa only [key,if_neg x0,if_neg y0,if_pos x1,if_pos y1] using eq
    exact fieldExt x.val y.val a (by omega)
  have y1 : 2*y.val.r≠(y.val.a:ℤ) := by
    intro p
    exact (by decide : (2:Fin 3)≠1) (by simpa only [label,if_neg x0,if_neg y0,if_neg x1,if_pos p] using lab)
  have d : disc N≤0 := by unfold disc; omega
  have xt := ((ambiguous d x.val x.property).resolve_left x0).resolve_left x1
  have yt := ((ambiguous d y.val y.property).resolve_left y0).resolve_left y1
  have tap : (x.val.a:ℤ)-x.val.r=(y.val.a:ℤ)-y.val.r := by
    have ec := congrArg (fun a : ℕ => (a:ℤ)) eq
    simpa only [key,if_neg x0,if_neg y0,if_neg x1,if_neg y1,
      Int.toNat_of_nonneg (tiePositive x.val).le,Int.toNat_of_nonneg (tiePositive y.val).le] using ec
  have add : (x.val.a:ℤ)+x.val.r=(y.val.a:ℤ)+y.val.r := by
    apply mul_left_cancel₀ (tiePositive x.val).ne'
    rw [tieProduct x.val xt,tap,tieProduct y.val yt]
  exact fieldExt x.val y.val (by omega) (by omega)

theorem classCardBound {N : ℕ} [IsDomain (Zsqrtd (disc N))] (hn : 0<N) :
    Nat.card (SquareClasses N) ≤ 3*(12*N).divisors.card := by
  rw [←Nat.card_congr (classesEquiv hn)]
  have h := Nat.card_le_card_of_injective (encode hn) (encodeInjective hn)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using h

theorem divisorCountBound {N : ℕ} (hn : N≠0) : N.divisors.card≤2^N.primeFactorsList.length := by
  let L := N.primeFactorsList.sublists.map List.prod
  have sub : N.divisors ⊆ L.toFinset := by
    intro a ha
    rw [List.mem_toFinset,List.mem_map]
    have mem := Nat.primeFactorsList_sublist_of_dvd (Nat.dvd_of_mem_divisors ha) hn
    exact ⟨a.primeFactorsList,List.mem_sublists.mpr mem,Nat.prod_primeFactorsList (Nat.pos_of_mem_divisors ha).ne'⟩
  exact (card_le_card sub).trans ((List.toFinset_card_le L).trans_eq (by
    simp only [L,List.length_map,List.length_sublists]))

theorem classMultiplicityBound {N : ℕ} [IsDomain (Zsqrtd (disc N))] (hn : 0<N) :
    Nat.card (SquareClasses N) ≤ 3*2^(3+N.primeFactorsList.length) := by
  apply (classCardBound hn).trans
  have p := divisorCountBound (mul_ne_zero (by decide : (12:ℕ)≠0) hn.ne')
  have length_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
    simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul ha hb).length_eq
  have length_twelve : (12:ℕ).primeFactorsList.length=3 := by
    change ((2*2*3:ℕ).primeFactorsList).length=3
    rw [length_mul (by decide : (2*2:ℕ)≠0) (by decide : (3:ℕ)≠0),
      length_mul (by decide : (2:ℕ)≠0) (by decide : (2:ℕ)≠0),
      Nat.primeFactorsList_prime Nat.prime_two, Nat.primeFactorsList_prime Nat.prime_three] <;> rfl
  rw [length_mul (by decide : (12:ℕ)≠0) hn.ne', length_twelve] at p
  exact Nat.mul_le_mul_left _ p

def Rough (N : ℕ) : Prop := ∀ p : ℕ, p.Prime → p≤2^topBits N → ¬p∣N

private theorem powLengthLeProd {Y : ℕ} (l : List ℕ) (h : ∀p∈l,Y≤p) : Y^l.length≤l.prod := by
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (h p (List.mem_cons_self))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem roughMultiplicity : ∀ᶠ N : ℕ in atTop,
    Rough N → (N.primeFactorsList.length:ℝ) ≤ (5/3:ℝ)*rootScale N := by
  filter_upwards [mainRanges,geometry,workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N main geo wp hn
  intro rough
  have factors : ∀ p ∈ N.primeFactorsList, 2^topBits N ≤ p := by
    intro p hp
    obtain ⟨pp,pN⟩ := (Nat.mem_primeFactorsList hn.ne').mp hp
    exact (lt_of_not_ge (fun h => rough p pp h pN)).le
  have base := (powLengthLeProd N.primeFactorsList factors).trans_eq (Nat.prod_primeFactorsList hn.ne')
  have real : (((2:ℝ)^topBits N)^N.primeFactorsList.length)≤(N:ℝ) := by exact_mod_cast base
  have lp := log_le_log (by positivity) real
  rw [log_pow,log_pow,←rootIdentity geo.1 geo.2.1] at lp
  have payment := mul_le_mul_of_nonneg_left main.1 (Nat.cast_nonneg (N.primeFactorsList.length) : (0:ℝ)≤N.primeFactorsList.length)
  have debit : ((3/5:ℝ)*(N.primeFactorsList.length:ℝ))*workScale N ≤ rootScale N*workScale N := calc
    _ = (N.primeFactorsList.length:ℝ)*((3/5:ℝ)*workScale N) := by ring
    _ ≤ _ := payment.trans (by simpa only [mul_assoc] using lp)
  have low := (mul_le_mul_iff_left₀ wp).mp debit
  linarith only [low]

theorem orderDomain {N : ℕ} (hn : 0<N) : IsDomain (Zsqrtd (disc N)) := by
  have d : disc N<0 := neg_neg_of_pos (mul_pos (by norm_num) (Int.natCast_pos.mpr hn))
  letI : NoZeroDivisors (Zsqrtd (disc N)) := ⟨by
    intro x y h
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero] at e
    exact (mul_eq_zero.mp e).imp ((Zsqrtd.norm_eq_zero_iff d x).mp) ((Zsqrtd.norm_eq_zero_iff d y).mp)⟩
  exact NoZeroDivisors.to_isDomain _

/-- The cardinality of the kernel of squaring in the actual private class group. -/
def squareMapCard (N : ℕ) : ℕ := if hn : 0<N then
  letI := orderDomain hn
  Nat.card (SquareClasses N)
else 1

theorem squareMapCard_eq {N : ℕ} [IsDomain (Zsqrtd (disc N))] (hn : 0<N) :
    squareMapCard N = Nat.card (SquareClasses N) := by
  rw [squareMapCard,dif_pos hn]

theorem squareMapCard_positive {N : ℕ} (hn : 0<N) : 0<squareMapCard N := by
  letI := orderDomain hn
  rw [squareMapCard_eq hn]
  letI : Finite (SquareClasses N) := Finite.of_equiv (SquareForms N) (classesEquiv hn)
  letI : Nonempty (SquareClasses N) := ⟨⟨1,one_pow _⟩⟩
  exact Nat.card_pos

theorem squareMapCard_bound {N : ℕ} (hn : 0<N) : squareMapCard N ≤3*2^(3+N.primeFactorsList.length) := by
  letI := orderDomain hn
  rw [squareMapCard_eq hn]
  exact classMultiplicityBound hn

theorem roughLimit : Tendsto (fun N : ℕ =>
    if Rough N then log (squareMapCard N:ℝ)/H N else 0) atTop (𝓝 0) := by
  have bit : 0<log 2 := log_pos (by norm_num)
  have three : 0≤log 3 := log_nonneg (by norm_num)
  have cost := timeTop.inv_tendsto_atTop.const_mul (log 3+3*log 2)
  have price := lamTop.inv_tendsto_atTop.const_mul ((5/3:ℝ)*log 2)
  have upper : Tendsto (fun N : ℕ => (log 3+3*log 2)/H N+((5/3:ℝ)*log 2)/lam N)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,div_eq_mul_inv,Pi.inv_apply] using cost.add price
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_gt_atTop (0:ℕ),timeTop.eventually_gt_atTop 0] with N hn Hp
    have low : (1:ℝ)≤squareMapCard N := by exact_mod_cast squareMapCard_positive hn
    by_cases r : Rough N
    · rw [if_pos r]
      exact div_nonneg (log_nonneg low) Hp.le
    · rw [if_neg r]
  · filter_upwards [eventually_gt_atTop (0:ℕ),timeTop.eventually_gt_atTop 0,
      lamTop.eventually_gt_atTop 0,geometry,roughMultiplicity] with N hn Hp lp geo bound
    by_cases r : Rough N
    · rw [if_pos r]
      have a : 0<(squareMapCard N:ℝ) := Nat.cast_pos.mpr (squareMapCard_positive hn)
      have card : (squareMapCard N:ℝ) ≤ 3*(2:ℝ)^(3+N.primeFactorsList.length) := by
        exact_mod_cast squareMapCard_bound hn
      have z := log_le_log a card
      rw [log_mul (by norm_num) (pow_ne_zero _ (by norm_num)),log_pow,Nat.cast_add] at z
      simp only [Nat.cast_ofNat,add_mul,←add_assoc] at z
      have mn := mul_le_mul_of_nonneg_right (bound r) bit.le
      have costOfCard : log (squareMapCard N:ℝ)≤log 3+3*log 2+((5/3:ℝ)*rootScale N)*log 2 := by
        exact z.trans (add_le_add_right mn _)
      apply (div_le_div_of_nonneg_right costOfCard Hp.le).trans_eq
      rw [add_div]
      have ap : 0<rootScale N := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
      change (log 3+3*log 2)/H N+((5/3:ℝ)*rootScale N)*log 2/(rootScale N*lam N)=_
      congr 1
      field_simp [ap.ne',lp.ne']
    · rw [if_neg r]
      exact add_nonneg (div_nonneg (add_nonneg three (mul_nonneg (by norm_num) bit.le)) Hp.le)
        (div_nonneg (mul_nonneg (by norm_num) bit.le) lp.le)

theorem eventualCap {ε : ℝ} (εp : 0<ε) : ∀ᶠ N : ℕ in atTop,
    Rough N → (squareMapCard N:ℝ) ≤ exp (ε*H N) := by
  filter_upwards [roughLimit.eventually (gt_mem_nhds εp),timeTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with N h Hp hn
  intro rough
  have stretch : log (squareMapCard N:ℝ)/H N<ε := by simpa only [if_pos rough] using h
  have expBound := exp_lt_exp.mpr ((div_lt_iff₀ Hp).mp stretch)
  have positive : 0<(squareMapCard N:ℝ) := Nat.cast_pos.mpr (squareMapCard_positive hn)
  simpa only [exp_log positive] using expBound.le

end MainPrivateGenusLimit
#print axioms MainPrivateGenusLimit.ambiguous
#print axioms MainPrivateGenusLimit.classMultiplicityBound
#print axioms MainPrivateGenusLimit.roughLimit
#print axioms MainPrivateGenusLimit.eventualCap
