module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Astra 6.2. The conjugate product over the two secants at a kernel
point rules out any genuine finite pole of a proper rational invariant.
Only polynomial products and evaluations are needed for this step. -/
noncomputable section
namespace EllipticVeluCosetNorm
open Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 16000

variable {K : Type*} [Field K]

def secantX (u v t x y : K) : K :=
  u+(t*(x-u)+2*v^2-2*v*y)/(x-u)^2

def secantDen (u : K) : K[X] := (X-C u)^2

def numeratorAt (u v t c : K) : K[X] :=
  C (u-c)*secantDen u+(C t*(X-C u)+C (2*v^2))

def normFactor (S : K[X]) (u v t c : K) : K[X] :=
  (numeratorAt u v t c)^2-C (4*v^2)*S

def normNumerator (S : K[X]) (u v t : K) (P : K[X]) : K[X] :=
  C (P.leadingCoeff^2)*(P.roots.map (normFactor S u v t)).prod

private theorem denMonic (u : K) : (secantDen u).Monic :=
  (monic_X_sub_C u).pow 2

private theorem denDegree (u : K) : (secantDen u).natDegree=2 := by
  rw [secantDen,natDegree_pow,natDegree_X_sub_C,mul_one]

private theorem tailDegree (u v t : K) :
    (C t*(X-C u)+C (2*v^2)).natDegree≤1 := by
  apply (natDegree_add_le _ _).trans
  rw [natDegree_C,max_eq_left (Nat.zero_le _)]
  exact (natDegree_C_mul_le _ _).trans_eq (natDegree_X_sub_C u)

theorem factor_degree_other {S : K[X]} (degS : S.natDegree=3)
    {u v t c : K} (away : c≠u) : (normFactor S u v t c).natDegree=4 := by
  have left : (C (u-c)*secantDen u).natDegree=2 := by
    rw [natDegree_C_mul_of_mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr away.symm)
      (leadingCoeff_ne_zero.mpr (denMonic u).ne_zero)),denDegree]
  have num : (numeratorAt u v t c).natDegree=2 := by
    unfold numeratorAt
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [left]; exact (tailDegree u v t).trans_lt (by decide)),left]
  have first : ((numeratorAt u v t c)^2).natDegree=4 := by rw [natDegree_pow,num]
  have last : (C (4*v^2)*S).natDegree<4 :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [degS]; decide)
  unfold normFactor
  exact (natDegree_sub_eq_left_of_natDegree_lt (first.symm ▸ last)).trans first

theorem factor_degree_pole {S : K[X]} (degS : S.natDegree=3) (two : (2:K)≠0)
    {u v t : K} (simple : v=0 → t≠0) :
    (normFactor S u v t u).natDegree=if v=0 then 2 else 3 := by
  by_cases h : v=0
  · have term : (C t*(X-C u)).natDegree=1 := by
      rw [natDegree_C_mul_of_mul_ne_zero (mul_ne_zero (simple h)
        (leadingCoeff_ne_zero.mpr (X_sub_C_ne_zero u))),natDegree_X_sub_C]
    simp only [h,if_pos,normFactor,numeratorAt,sub_self,map_zero,zero_mul,mul_zero,zero_add,
      zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_zero,natDegree_pow,term]
  · have top : (C (4*v^2)*S).natDegree=3 := by
      have four : (4:K)≠0 := by simpa only [show (4:K)=(2:K)^2 by norm_num] using pow_ne_zero 2 two
      have S0 : S≠0 := by intro z; rw [z,natDegree_zero] at degS; omega
      rw [natDegree_C_mul_of_mul_ne_zero
        (mul_ne_zero (mul_ne_zero four (pow_ne_zero 2 h)) (leadingCoeff_ne_zero.mpr S0)),degS]
    have lower : ((numeratorAt u v t u)^2).natDegree<3 := by
      simp only [numeratorAt,sub_self,map_zero,zero_mul,zero_add,natDegree_pow]
      have lower := tailDegree u v t
      omega
    rw [if_neg h,normFactor,←natDegree_neg,neg_sub,
      natDegree_sub_eq_left_of_natDegree_lt (top.symm ▸ lower),top]

theorem norm_degree {S : K[X]} (degS : S.natDegree=3) (two : (2:K)≠0)
    {u v t : K} (simple : v=0 → t≠0) (P : K[X]) (P0 : P≠0) :
    (normNumerator S u v t P).natDegree=(P.roots.map (fun c=>(normFactor S u v t c).natDegree)).sum ∧
      normNumerator S u v t P≠0 := by
  classical
  have each (c : K) : normFactor S u v t c≠0 := by
    intro zero
    by_cases h : c=u
    · subst c
      have d := factor_degree_pole degS two simple (u:=u)
      rw [zero,natDegree_zero] at d
      have impossible : (0:ℕ)≠(if v=0 then 2 else 3) := by
        split <;> decide
      exact impossible d
    · have d := factor_degree_other degS h (v:=v) (t:=t)
      rw [zero,natDegree_zero] at d
      omega
  let roots := P.roots.map (normFactor S u v t)
  have rootsNZ : (0:K[X])∉roots := by
    intro h
    obtain ⟨c,_,eq⟩ := Multiset.mem_map.mp h
    exact each c eq
  have prodNZ : roots.prod≠0 := Multiset.prod_ne_zero rootsNZ
  have coeff := pow_ne_zero 2 (leadingCoeff_ne_zero.mpr P0)
  refine ⟨?_,mul_ne_zero (fun h=>coeff (C_eq_zero.mp h)) prodNZ⟩
  rw [normNumerator,natDegree_C_mul_of_mul_ne_zero (mul_ne_zero coeff (leadingCoeff_ne_zero.mpr prodNZ)),
    natDegree_multiset_prod _ rootsNZ,Multiset.map_map,Function.comp_def]

theorem norm_degree_no_pole [IsAlgClosed K] {S : K[X]} (degS : S.natDegree=3)
    (two : (2:K)≠0) {u v t : K} (simple : v=0 → t≠0)
    {P : K[X]} (P0 : P≠0) (nonroot : P.eval u≠0) :
    (normNumerator S u v t P).natDegree=4*P.natDegree := by
  classical
  rw [(norm_degree degS two simple P P0).1]
  have constant : P.roots.map (fun c=>(normFactor S u v t c).natDegree)=P.roots.map (fun _=>4) := by
    apply Multiset.map_congr rfl
    intro c hc
    exact factor_degree_other degS (fun eq=>nonroot (by subst c; exact (mem_roots P0).mp hc))
  rw [constant,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_comm]
  exact congrArg (fun n=>4*n) (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

theorem norm_degree_at_pole [IsAlgClosed K] {S : K[X]} (degS : S.natDegree=3)
    (two : (2:K)≠0) {u v t : K} (simple : v=0 → t≠0)
    {Q : K[X]} (Q0 : Q≠0) (root : Q.eval u=0) :
    (normNumerator S u v t Q).natDegree<4*Q.natDegree := by
  classical
  rw [(norm_degree degS two simple Q Q0).1]
  have degree_le (c : K) : (normFactor S u v t c).natDegree≤4 := by
    by_cases h : c=u
    · subst c
      rw [factor_degree_pole degS two simple]
      split <;> decide
    · rw [factor_degree_other degS h]
  have strict : (normFactor S u v t u).natDegree<4 := by
    rw [factor_degree_pole degS two simple]
    split <;> decide
  have test := Multiset.sum_lt_sum (s:=Q.roots) (g:=fun _=>4) (fun i _=>degree_le i)
    ⟨u,(mem_roots Q0).mpr root,strict⟩
  rw [Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_comm] at test
  change (Q.roots.map (fun c => (normFactor S u v t c).natDegree)).sum < 4 * Q.roots.card at test
  rwa [← (IsAlgClosed.splits Q).natDegree_eq_card_roots] at test

theorem eval_factor {S : K[X]} {u v t x y : K} (off : x≠u) (source : y^2=S.eval x)
    (c : K) :
    (normFactor S u v t c).eval x=((secantDen u).eval x)^2*
      ((secantX u v t x y-c)*(secantX u v t x (-y)-c)) := by
  simp only [normFactor,numeratorAt,secantDen,secantX,eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_X]
  rw [←source]
  field_simp [sub_ne_zero.mpr off]
  ring

private theorem poly_roots_eval [IsAlgClosed K] (P : K[X]) (x : K) :
    P.eval x=P.leadingCoeff*(P.roots.map (fun c=>x-c)).prod :=
  (IsAlgClosed.splits P).eval_eq_prod_roots x

theorem eval_norm [IsAlgClosed K] {S : K[X]} {u v t x y : K}
    (off : x≠u) (source : y^2=S.eval x) (P : K[X]) :
    (normNumerator S u v t P).eval x=
      ((secantDen u).eval x)^(2*P.natDegree)*(P.eval (secantX u v t x y)*P.eval (secantX u v t x (-y))) := by
  rw [normNumerator,eval_mul,eval_C,eval_multiset_prod,Multiset.map_map]
  have factors : P.roots.map (Polynomial.eval x ∘ normFactor S u v t)=P.roots.map
      (fun c=>((secantDen u).eval x)^2*((secantX u v t x y-c)*(secantX u v t x (-y)-c))) := by
    apply Multiset.map_congr rfl
    intro c _
    exact eval_factor off source c
  rw [factors,Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    ←pow_mul,poly_roots_eval P (secantX u v t x y),poly_roots_eval P (secantX u v t x (-y))]
  have d : Multiset.card P.roots=P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  rw [d]
  ring

/-- A proper rational function invariant under translation by a kernel
point cannot have a genuine pole at the abscissa of that point. The
invariance is stated as an equality of cross products and is only used
off a finite set. -/
theorem no_pole [IsAlgClosed K] {S P Q : K[X]} {u v t : K} (degS : S.natDegree=3)
    (two : (2:K)≠0) (simple : v=0 → t≠0) (P0 : P≠0) (Q0 : Q≠0)
    (proper : P.natDegree<Q.natDegree) (nonroot : P.eval u≠0) (root : Q.eval u=0)
    (invariant : ∃ bad : Finset K,∀ x∉bad,∃ y : K,y^2=S.eval x ∧
        ∀ w : K,w=y ∨ w= -y →
          P.eval x*Q.eval (secantX u v t x w)=Q.eval x*P.eval (secantX u v t x w)) : False := by
  classical
  let D := secantDen u
  let PN := normNumerator S u v t P
  let QN := normNumerator S u v t Q
  let Pdeg := P.natDegree
  let Qdeg := Q.natDegree
  obtain ⟨bad,agree⟩ := invariant
  have identity : P^2*QN*D^(2*Pdeg)=Q^2*PN*D^(2*Qdeg) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have h : Set.Infinite ((↑(insert u bad):Set K)ᶜ) :=
      (Finset.finite_toSet (insert u bad)).infinite_compl
    apply h.mono
    intro x hx
    change x∉insert u bad at hx
    have different : x≠u := fun e=>hx (Finset.mem_insert.mpr (Or.inl e))
    have off : x∉bad := fun m=>hx (Finset.mem_insert.mpr (Or.inr m))
    obtain ⟨y,curve,same⟩ := agree x off
    simp only [Set.mem_setOf_eq]
    simp only [PN,QN,D,eval_norm different curve,eval_mul,eval_pow]
    let plus := secantX u v t x y
    let minus := secantX u v t x (-y)
    let d := (secantDen u).eval x
    let common := d^(2*Pdeg)*d^(2*Qdeg)
    have eqPlus : P.eval x*Q.eval plus=Q.eval x*P.eval plus := same y (Or.inl rfl)
    have eqMinus : P.eval x*Q.eval minus=Q.eval x*P.eval minus := same (-y) (Or.inr rfl)
    calc
      _ = common*((P.eval x*Q.eval plus)*(P.eval x*Q.eval minus)) := by
        change P.eval x^2*(d^(2*Qdeg)*(Q.eval plus*Q.eval minus))*d^(2*Pdeg)=_
        dsimp only [common]
        ring
      _ = common*((Q.eval x*P.eval plus)*(Q.eval x*P.eval minus)) := by rw [eqPlus,eqMinus]
      _ = _ := by
        change _=Q.eval x^2*(d^(2*Pdeg)*(P.eval plus*P.eval minus))*d^(2*Qdeg)
        dsimp only [common]
        ring
  have PN0 : PN≠0 := (norm_degree degS two simple P P0).2
  have QN0 : QN≠0 := (norm_degree degS two simple Q Q0).2
  have D0 : D≠0 := (denMonic u).ne_zero
  have dg := congrArg Polynomial.natDegree identity
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ P0) QN0) (pow_ne_zero _ D0),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ Q0) PN0) (pow_ne_zero _ D0),
    natDegree_mul (pow_ne_zero _ P0) QN0,natDegree_mul (pow_ne_zero _ Q0) PN0,
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    show D.natDegree=2 from denDegree u,show PN.natDegree=4*P.natDegree from
      norm_degree_no_pole degS two simple P0 nonroot] at dg
  have bound : QN.natDegree<4*Q.natDegree := norm_degree_at_pole degS two simple Q0 root
  change Pdeg<Qdeg at proper
  change QN.natDegree<4*Qdeg at bound
  change 2*Pdeg+QN.natDegree+(2*Pdeg)*2=2*Qdeg+4*Pdeg+(2*Qdeg)*2 at dg
  omega

end EllipticVeluCosetNorm
set_option linter.hashCommand false in
#print axioms EllipticVeluCosetNorm.norm_degree_at_pole
set_option linter.hashCommand false in
#print axioms EllipticVeluCosetNorm.no_pole
