module

public import LPPActualConductorSharp
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

/-! Astra 6.2. Prime-prefix reduction and the large-cutoff arithmetic in
LPP II Lemma 5.9. The two Rosser--Schoenfeld inequalities are visible. -/
noncomputable section
namespace LPPPrimeProduct59
open scoped BigOperators
open LPPActualConductorSharp
set_option maxHeartbeats 12500000
set_option maxRecDepth 16000

def primes (x : ℕ) : Finset ℕ := (Finset.range (x+1)).filter Nat.Prime

def primorial (P : Finset ℕ) : ℕ := ∏ p∈P,p

def fraction (P : Finset ℕ) : ℝ := ∏ p∈P,(1-1/(p:ℝ))

def scale (P : Finset ℕ) : ℝ := Real.log (Real.log (max (primorial P:ℝ) 6000))

def value (P : Finset ℕ) : ℝ := scale P*fraction P

theorem scale_pos (P : Finset ℕ) : 0<scale P := by
  have h : (6000:ℝ)≤max (primorial P:ℝ) 6000 := le_max_right _ _
  have h' : Real.exp 1<max (primorial P:ℝ) 6000 :=
    (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286:ℝ)<6000)).trans_le h
  exact Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith only [h])).mpr h')

theorem fraction_pos (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) : 0<fraction P := by
  apply Finset.prod_pos
  intro p hp
  have hp1 : (1:ℝ)<p := by exact_mod_cast (hP p hp).one_lt
  have h : 1/(p:ℝ)<1 := (div_lt_one (by linarith)).mpr hp1
  linarith only [h]

theorem scale_le {P Q : Finset ℕ} (h : primorial P≤primorial Q) : scale P≤scale Q := by
  have hc : (primorial P:ℝ)≤primorial Q := by exact_mod_cast h
  have le := max_le_max hc (le_refl (6000:ℝ))
  have bp : 0<max (primorial P:ℝ) 6000 := (by norm_num : (0:ℝ)<6000).trans_le (le_max_right _ _)
  have hp : 0<Real.log (max (primorial P:ℝ) 6000) := Real.log_pos
    ((by norm_num : (1:ℝ)<6000).trans_le (le_max_right _ _))
  exact Real.log_le_log hp (Real.log_le_log bp le)

private theorem belowNth (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (i : Fin P.card) :
    Nat.nth Nat.Prime i.val≤P.orderEmbOfFin rfl i := by
  let pred := fun p : ℕ=>p∈P
  have finite : (setOf pred).Finite := P.finite_toSet
  have finEq : finite.toFinset=P := by
    ext n
    rw [finite.mem_toFinset] <;> rfl
  have hi : i.val<finite.toFinset.card := by rw [finEq]; exact i.isLt
  have atIndex : Nat.nth pred i.val=P.orderEmbOfFin rfl i := by
    convert Nat.nth_eq_orderEmbOfFin finite hi using 1
    have e {S T : Finset ℕ} (h : S=T) (n : ℕ) (hs : n<S.card) (ht : n<T.card) :
        S.orderEmbOfFin rfl ⟨n,hs⟩=T.orderEmbOfFin rfl ⟨n,ht⟩ := by subst T; rfl
    exact e finEq.symm _ _ _
  have le := Nat.count_mono_left (n:=P.orderEmbOfFin rfl i) (fun k _ hk => hP k hk)
  rw [←atIndex, Nat.count_nth_of_lt_card_finite finite hi,atIndex] at le
  have prime := hP _ (P.orderEmbOfFin_mem rfl i)
  have := (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr le
  rwa [Nat.nth_count prime] at this

private theorem prefix_eq (P : Finset ℕ) (nonempty : P.Nonempty) :
    primes (Nat.nth Nat.Prime (P.card-1)) =
      ((Finset.univ : Finset (Fin P.card)).image (fun i=>Nat.nth Nat.Prime i.val)) := by
  ext q
  simp only [primes,Finset.mem_filter,Finset.mem_range,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨bound,prime⟩
    let n := Nat.count Nat.Prime q
    have he : Nat.nth Nat.Prime n=q := Nat.nth_count prime
    have k : n≤P.card-1 := (Nat.nth_le_nth Nat.infinite_setOf_prime).mp
      (he.symm ▸ Nat.le_of_lt_succ bound)
    have pos := Finset.card_pos.mpr nonempty
    exact ⟨⟨n,by omega⟩,he⟩
  · rintro ⟨i,rfl⟩
    have le : i.val≤P.card-1 := by have h:=i.isLt; omega
    exact ⟨Nat.lt_succ_of_le ((Nat.nth_le_nth Nat.infinite_setOf_prime).mpr le),Nat.prime_nth_prime _⟩

theorem prefix_min (P : Finset ℕ) (nonempty : P.Nonempty) (hP : ∀ p∈P,p.Prime) :
    value (primes (Nat.nth Nat.Prime (P.card-1)))≤value P := by
  classical
  let Q := primes (Nat.nth Nat.Prime (P.card-1))
  let E := P.orderIsoOfFin rfl
  let f (i : Fin P.card) := Nat.nth Nat.Prime i.val
  have inj : Function.Injective f := (Nat.nth_injective Nat.infinite_setOf_prime).comp Fin.val_injective
  have b (i : Fin P.card) : f i≤(E i:ℕ) := belowNth P hP i
  have prim : primorial Q≤primorial P := by
    unfold primorial
    have RHS : (∏ i : Fin P.card,(E i:ℕ))=∏ p∈P,p :=
      (Equiv.prod_comp E.toEquiv (fun i : P=>(i:ℕ))).trans (Finset.prod_coe_sort P (fun p : ℕ=>p))
    dsimp only [Q]
    rw [prefix_eq P nonempty,Finset.prod_image (fun _ _ _ _ e=>inj e),←RHS]
    exact Finset.prod_le_prod' (fun i _=>b i)
  have ratio : fraction Q≤fraction P := by
    unfold fraction
    have RHS : (∏ i : Fin P.card,(1-1/((E i:ℕ):ℝ)))=∏ p∈P,(1-1/(p:ℝ)) :=
      (Equiv.prod_comp E.toEquiv (fun i : P=>1-1/((i:ℕ):ℝ))).trans
        (Finset.prod_coe_sort P (fun p : ℕ=>1-1/(p:ℝ)))
    dsimp only [Q]
    rw [prefix_eq P nonempty,Finset.prod_image (fun _ _ _ _ e=>inj e),←RHS]
    apply Finset.prod_le_prod₀
    · intro i _
      have hp : (1:ℝ)<f i := by exact_mod_cast (Nat.prime_nth_prime i.val).one_lt
      have h : (1:ℝ)/(f i:ℝ)<1 := (div_lt_one (by linarith)).mpr hp
      linarith only [h]
    · intro i _
      have hp : (0:ℝ)<f i := by exact_mod_cast (Nat.prime_nth_prime i.val).pos
      have le : (f i:ℝ)≤((E i:ℕ):ℝ) := by exact_mod_cast b i
      exact sub_le_sub_left (one_div_le_one_div_of_le hp le) 1
  exact mul_le_mul (scale_le prim) ratio (fraction_pos Q (fun _ h=>(Finset.mem_filter.mp h).2)).le
    (scale_pos P).le

/-- The exact two estimates quoted from Rosser--Schoenfeld [13],
3.16 and 3.30, in LPP II §5, evaluated at integral cutoffs. -/
structure RosserSchoenfeld : Prop where
  theta : ∀ x : ℕ,41≤x →
    (x:ℝ)*(1-1/Real.log x)<Real.log (primorial (primes x):ℝ)
  mertens : ∀ x : ℕ,1<x →
    (fraction (primes x))⁻¹ <
      Real.exp Real.eulerMascheroniConstant*(Real.log x+1/Real.log x)

private theorem eta_lt : Real.exp Real.eulerMascheroniConstant<(39/20:ℝ) := by
  have h := Real.exp_lt_exp.mpr Real.eulerMascheroniConstant_lt_two_thirds
  have cub : (Real.exp (2/3:ℝ))^3=(Real.exp 1)^2 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
    congr 1
    norm_num
  have e := Real.exp_one_lt_d9
  have ee : (Real.exp 1)^2<(2.7182818286:ℝ)^2 :=
    pow_lt_pow_left₀ e (Real.exp_pos _).le (by decide : 2≠(0:ℕ))
  have cmp : (2.7182818286:ℝ)^2<(39/20:ℝ)^3 := by norm_num
  have t : Real.exp (2/3:ℝ)<(39/20:ℝ) := by
    by_contra! le
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤39/20) le 3
    exact (not_le_of_gt (ee.trans cmp)) (cub ▸ pow)
  exact h.trans t

private theorem exp17quarter : Real.exp (17/4:ℝ)<79 := by
  have e : Real.exp (1/4:ℝ)≤4/3 := by
    have := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)<1)
    norm_num at this ⊢
    exact this
  have k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  rw [show (17/4:ℝ)=(4:ℕ)*(1:ℝ)+1/4 by norm_num,Real.exp_add,Real.exp_nat_mul]
  exact (mul_le_mul k e (Real.exp_pos _).le (by positivity)).trans_lt (by norm_num)

theorem large (H : RosserSchoenfeld) (x : ℕ) (big : 79≤x) :
    1/5≤(value (primes x))^2 := by
  let u := Real.log (x:ℝ)
  let q := fraction (primes x)
  have x0 : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have x79 : (79:ℝ)≤x := by exact_mod_cast big
  have ub : 17/4<u := (Real.lt_log_iff_exp_lt x0).mpr (exp17quarter.trans_le x79)
  have u0 : 0<u := by linarith only [ub]
  have u1 : 0<u-1 := by linarith only [ub]
  have w0 : 0<1-1/u := by
    have := (div_lt_one u0).mpr (show (1:ℝ)<u by linarith only [ub])
    linarith
  have ly : -1/(u-1)≤Real.log (1-1/u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr w0)
    rw [Real.log_inv] at h
    have id : (1-1/u)⁻¹-1=1/(u-1) := by
      field_simp [u0.ne',u1.ne'] <;> ring
    rw [id] at h
    simpa only [neg_div,neg_neg] using neg_le_neg h
  have lbd : -(4/13:ℝ)≤Real.log (1-1/u) := by
    have le := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13/4)
      (show (13/4:ℝ)≤u-1 by linarith only [ub])
    have le' : (1:ℝ)/(u-1)≤4/13 := le.trans (by norm_num)
    exact (neg_le_neg le').trans (by simpa only [neg_div] using ly)
  have uy := H.theta x (by omega)
  change (x:ℝ)*(1-1/u)<Real.log (primorial (primes x):ℝ) at uy
  have ys : u+Real.log (1-1/u)≤scale (primes x) := by
    have h : (x:ℝ)*(1-1/u)≤Real.log (max (primorial (primes x):ℝ) 6000) := by
      have p0 : 0<(primorial (primes x):ℝ) := by
        have pp : 0<primorial (primes x) := Finset.prod_pos (fun p hp=>
          (Finset.mem_filter.mp hp).2.pos)
        exact_mod_cast pp
      exact uy.le.trans (Real.log_le_log p0 (le_max_left _ _))
    have hh := Real.log_le_log (mul_pos x0 w0) h
    rwa [Real.log_mul x0.ne' w0.ne'] at hh
  have urec : (1:ℝ)/u≤4/17 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<17/4) ub.le).trans (by norm_num)
  have lhs : (7/8:ℝ)*(u+1/u)≤scale (primes x) := by
    linarith only [ub,lbd,ys,urec]
  have q0 : 0<q := fraction_pos _ (fun _ h=>(Finset.mem_filter.mp h).2)
  have hq := H.mertens x (by omega)
  change q⁻¹<Real.exp Real.eulerMascheroniConstant*(u+1/u) at hq
  have upper : q⁻¹<(39/20:ℝ)*(u+1/u) :=
    hq.trans (mul_lt_mul_of_pos_right eta_lt (by positivity))
  have hprod := (mul_lt_mul_of_pos_right upper q0)
  rw [inv_mul_cancel₀ q0.ne'] at hprod
  have lower : (35/78:ℝ)≤value (primes x) := by
    have s := mul_le_mul_of_nonneg_right lhs q0.le
    change (7/8:ℝ)*(u+1/u)*q≤value (primes x) at s
    linarith only [s,hprod]
  exact (by norm_num : (1/5:ℝ)≤(35/78)^2).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤35/78) lower 2)

end LPPPrimeProduct59

set_option linter.hashCommand false in
#print axioms LPPPrimeProduct59.prefix_min
set_option linter.hashCommand false in
#print axioms LPPPrimeProduct59.large
