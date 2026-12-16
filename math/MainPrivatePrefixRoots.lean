module

public import KalaiHenselRoot
public import MainPrivateScreenRepresented

@[expose] public section

/-! Astra 6.2. Adding prescribed distinct unramified private factors
costs at most one sign per prime in the actual modular root population. -/
noncomputable section
namespace MainPrivatePrefixRoots
open Finset KalaiClassLaw KalaiRootCRT
open scoped Classical BigOperators
set_option maxRecDepth 13000
set_option maxHeartbeats 2200000

theorem power_add_factor {D : ℤ} {p : ℕ} (hp : p.Prime) (odd : p≠2)
    (unit : ¬(p:ℤ)∣D) (e : ℕ) :
    count D (p^(e+1))≤2*count D (p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases root : Nonempty (ModularRoot D p)
  · obtain ⟨w⟩ := root
    rw [KalaiHenselRoot.local_count odd unit w e]
    cases e with
    | zero => simp [count_one]
    | succ e => rw [KalaiHenselRoot.local_count odd unit w e]; decide
  · rw [KalaiHenselRoot.local_empty_of_base_empty (Nat.succ_pos e) root]
    exact Nat.zero_le _

theorem add_factor {D : ℤ} {p m : ℕ} (hp : p.Prime) (odd : p≠2)
    (unit : ¬(p:ℤ)∣D) (positive : 0<m) :
    count D (p*m)≤2*count D m := by
  let e := m.factorization p
  let c := m/p^e
  have cCop : p.Coprime c := Nat.coprime_ordCompl hp positive.ne'
  have hd : p^e∣m := (hp.pow_dvd_iff_le_factorization positive.ne').mpr le_rfl
  have mc : p^e*c=m := Nat.mul_div_cancel' hd
  have mul : p*m=p^(e+1)*c := by rw [←mc,pow_succ',mul_assoc]
  rw [mul,count_coprime D (cCop.pow_left _),←mc,count_coprime D (cCop.pow_left e)]
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right (count D c) (power_add_factor hp odd unit e)

theorem add_prefix (D : ℤ) (S : Finset ℕ)
    (unit : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬(p:ℤ)∣D)
    {m : ℕ} (positive : 0<m) :
    count D ((∏ p∈S,p)*m)≤2^S.card*count D m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have one := unit p (mem_insert_self _ _)
    have pos : 0<∏ q∈S,q := Finset.prod_pos (fun p hp => (unit p (mem_insert_of_mem hp)).1.pos)
    have bound := add_factor one.1 one.2.1 one.2.2 (Nat.mul_pos pos positive)
    rw [Finset.prod_insert fresh,mul_assoc,Finset.card_insert_of_notMem fresh,pow_succ']
    apply bound.trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 (ih (fun q hq => unit q (mem_insert_of_mem hq)))

private theorem leading_fibre (N a : ℕ) (apos : 0<a) :
    Nat.card {x : Reduced N // x.1 = a} ≤ count (disc N) a := by
  letI : NeZero a := ⟨apos.ne'⟩
  letI : Finite (CenteredRoot (disc N) a) := Finite.of_equiv _ (centered_equiv (disc N) a)
  let centre (x : {x : Reduced N // x.1 = a}) : CenteredRoot (disc N) a := by
    have ea : x.1.a=a := x.2
    refine ⟨x.1.r,?_,?_,?_⟩
    · simpa only [ea] using x.1.lower
    · simpa only [ea] using x.1.upper
    · simpa only [ea] using x.1.divides
  have inj : Function.Injective centre := by
    intro x y h
    have r := congrArg (fun z : CenteredRoot (disc N) a => z.val) h
    have e : x.1.a = y.1.a := x.2.trans y.2.symm
    have ec : x.1.c=y.1.c := by
      apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr x.1.positive.ne')
      rw [x.1.equation,show x.1.r=y.1.r from r,e,y.1.equation]
    exact Subtype.ext (KalaiAcceptedIdeal.Accepted.ext e r ec)
  rw [count,Nat.card_congr (centered_equiv (disc N) a)]
  exact Nat.card_le_card_of_injective centre inj

def divisibleForms (N d : ℕ) : Finset (Reduced N) :=
  Finset.univ.filter (fun z => d∣z.a)

theorem divisor_form_count {N : ℕ} (S : Finset ℕ)
    (unit : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬(p:ℤ)∣disc N) :
    let d := ∏ p∈S,p
    (divisibleForms N d).card≤
      2^S.card*∑ m∈Icc 1 (cap N/d),count (disc N) m := by
  intro d
  have dp : 0<d := Finset.prod_pos (fun p hp => (unit p hp).1.pos)
  let A := divisibleForms N d
  let f (x : Reduced N) := x.a/d
  have contain : ∀x∈A,f x∈Icc 1 (cap N/d) := by
    intro x hx
    have dvd := (mem_filter.mp hx).2
    have a : x.a≤cap N := Nat.le_sqrt'.mpr x.leading_square_bound
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd x.positive dvd) dp,Nat.div_le_div_right a⟩
  rw [Finset.card_eq_sum_card_fiberwise (f:=f) (s:=A) (t:=Icc 1 (cap N/d)) contain,mul_sum]
  apply sum_le_sum
  intro m hm
  have pos : 0<m := Nat.zero_lt_of_lt (mem_Icc.mp hm).1
  have subset : A.filter (fun x => f x=m)⊆univ.filter (fun x : Reduced N => x.a=d*m) := by
    intro x hx
    obtain ⟨hd,hf⟩ := mem_filter.mp hx
    have dvd : d∣x.a := (mem_filter.mp hd).2
    have eq : x.a=d*m := by rw [←hf]; exact (Nat.mul_div_cancel' dvd).symm
    exact mem_filter.mpr ⟨mem_univ _,eq⟩
  have fib : (univ.filter (fun x : Reduced N => x.a=d*m)).card≤count (disc N) (d*m) := by
    have e := leading_fibre N (d*m) (Nat.mul_pos dp pos)
    rwa [Nat.card_eq_fintype_card,Fintype.card_subtype] at e
  exact (card_le_card subset).trans (fib.trans (add_prefix (disc N) S unit pos))

end MainPrivatePrefixRoots
