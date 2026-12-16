module

public import PublicRootSearch
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.GetD

@[expose] public section

/-! Astra 6.2. Arithmetic on actual integer coefficient words in the
monic order. The operations contain only integer and list computation. -/
namespace LiteralPublicOrder
open Polynomial
open scoped Polynomial
set_option maxHeartbeats 3500000

abbrev Word := List ℤ

noncomputable def value : Word → ℤ[X]
  | [] => 0
  | a::p => C a + X * value p

def add : Word → Word → Word
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q

def scale (a : ℤ) (p : Word) : Word := p.map (a*·)

def sub (p q : Word) : Word := add p (scale (-1) q)

def convolve : Word → Word → Word
  | [],_ => []
  | a::p,q => add (scale a q) (0::convolve p q)

noncomputable def modulus (low : Word) : ℤ[X] := value low + X^low.length

def initial (d : ℕ) (a : ℤ) : Word :=
  match d with
  | 0 => []
  | d+1 => a :: List.replicate d 0

def step (low p : Word) (a : ℤ) : Word :=
  add (a::p.dropLast) (scale (-(p.getLast?).getD 0) low)

def reduce (low : Word) : Word → Word
  | [] => List.replicate low.length 0
  | a::p => step low (reduce low p) a

def multiply (low p q : Word) : Word := reduce low (convolve p q)

noncomputable def inOrder (low p : Word) : AdjoinRoot (modulus low) := AdjoinRoot.mk _ (value p)

def coefficientMod (q : ℤ) (p : Word) : Word := p.map (HenselCertificate.center q)

def coefficientDiv (q : ℤ) (p : Word) : Word := p.map (· / q)

def divisible (q : ℤ) (p : Word) : Bool := p.all (fun a => decide (q ∣ a))

@[simp] theorem coeff_value (p : Word) (i : ℕ) :
    (value p).coeff i = p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [value,List.getD]
  | cons a p ih =>
    cases i with
    | zero => simp [value,List.getD]
    | succ i =>
      simp [value,ih,List.getD]
      rw [← C_eq_intCast]
      exact coeff_C_succ

theorem value_degree (p : Word) : (value p).degree<p.length := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [coeff_value,List.getD_eq_default]
  exact hi

@[simp] theorem add_length (p q : Word) : (add p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add,ih,Nat.succ_max_succ]

@[simp] theorem value_add (p q : Word) : value (add p q)=value p+value q := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a p ih =>
    cases q with
    | nil => simp [add,value]
    | cons b q => simp only [add,value,map_add,ih]; ring

@[simp] theorem value_scale (a : ℤ) (p : Word) : value (scale a p)=C a*value p := by
  induction p with
  | nil => simp [value,scale]
  | cons b p ih =>
    change C (a*b)+X*value (scale a p)=_
    simp only [value,map_mul,ih]
    ring

@[simp] theorem value_sub (p q : Word) : value (sub p q)=value p-value q := by
  rw [sub,value_add,value_scale,map_neg,map_one]
  ring

@[simp] theorem value_convolve (p q : Word) : value (convolve p q)=value p*value q := by
  induction p with
  | nil => simp [value,convolve]
  | cons a p ih =>
    simp only [convolve,value_add,value_scale,value,ih,map_zero,zero_add]
    ring

theorem value_append (p : Word) (a : ℤ) : value (p++[a])=value p+X^p.length*C a := by
  induction p with
  | nil => simp [value]
  | cons b p ih =>
    change value (b::(p++[a]))=_
    simp only [value,List.length_cons,ih,pow_succ]
    ring

theorem value_zeros (d : ℕ) : value (List.replicate d 0)=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,value,ih]

theorem initial_length (d : ℕ) (a : ℤ) : (initial d a).length=d := by
  cases d <;> simp [initial]

theorem initial_value {d : ℕ} (pos : 0<d) (a : ℤ) : value (initial d a)=C a := by
  cases d with
  | zero => cases pos
  | succ d => simp [initial,value,value_zeros]

theorem modulus_lead (low : Word) : (modulus low).degree=low.length ∧ (modulus low).Monic := by
  have h : (value low).degree<(X^low.length : ℤ[X]).degree := by
    rw [degree_X_pow]
    exact value_degree low
  unfold modulus
  exact ⟨(degree_add_eq_right_of_degree_lt h).trans (degree_X_pow _),
    by rw [Monic,leadingCoeff_add_of_degree_lt h]; exact monic_X_pow _⟩

theorem modulus_degree (low : Word) : (modulus low).natDegree=low.length :=
  natDegree_eq_of_degree_eq_some (modulus_lead low).1

private theorem step_length (low p : Word) (pos : 0<low.length) (length : p.length=low.length)
    (a : ℤ) : (step low p a).length=low.length := by
  unfold step scale
  rw [add_length,List.length_cons,List.length_dropLast,List.length_map,length]
  omega

theorem reduce_length (low p : Word) (pos : 0<low.length) : (reduce low p).length=low.length := by
  induction p with
  | nil => simp [reduce]
  | cons a p ih => exact step_length low _ pos ih a

theorem multiply_length (low p q : Word) (pos : 0<low.length) :
    (multiply low p q).length=low.length := reduce_length _ _ pos

private theorem drop_last_value (p : Word) (ne : p≠[]) :
    value p=value p.dropLast+X^p.dropLast.length*C (p.getLast?.getD 0) := by
  have eq : p.dropLast++[p.getLast?.getD 0]=p := by
    apply List.dropLast_append_getLast?
    rw [List.getLast?_eq_getLast_of_ne_nil ne]
    rfl
  rw [←value_append,eq]

private theorem step_order (low p : Word) (pos : 0<low.length) (hp : p.length=low.length)
    (a : ℤ) : inOrder low (step low p a)=AdjoinRoot.mk (modulus low) (C a)+
      AdjoinRoot.mk (modulus low) X*inOrder low p := by
  have ne : p≠[] := by intro h; rw [h,List.length_nil] at hp; omega
  have top := drop_last_value p ne
  have arithmetic : p.dropLast.length+1=low.length := by
    rw [List.length_dropLast,hp]; omega
  have poly : value (step low p a) =
      C a+X*value p-C (p.getLast?.getD 0)*modulus low := by
    unfold step
    simp only [value_add,value_scale,value,map_neg,modulus]
    rw [top,←arithmetic,pow_succ]
    ring
  simp only [inOrder,poly,map_add,map_mul,map_sub,AdjoinRoot.mk_self,mul_zero,sub_zero]

theorem reduce_order (low p : Word) (pos : 0<low.length) :
    inOrder low (reduce low p)=inOrder low p := by
  induction p with
  | nil => simp [reduce,value,value_zeros,inOrder]
  | cons a p ih =>
    unfold reduce
    rw [step_order _ _ pos (reduce_length _ _ pos),ih]
    simp only [inOrder,value,map_add,map_mul]

theorem multiply_order (low p q : Word) (pos : 0<low.length) :
    inOrder low (multiply low p q)=inOrder low p*inOrder low q := by
  rw [multiply,reduce_order _ _ pos]
  simp only [inOrder,value_convolve,map_mul]

theorem reduced_poly (low p : Word) (length : p.length=low.length) :
    AdjoinRoot.modByMonicHom (modulus_lead low).2 (inOrder low p)=value p := by
  rw [inOrder,AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff (modulus_lead low).2).mpr]
  rw [(modulus_lead low).1,←length]
  exact value_degree p

theorem coordinate (low p : Word) (length : p.length=low.length) (i : Fin (modulus low).natDegree) :
    ((AdjoinRoot.powerBasisAux' (modulus_lead low).2).equivFun (inOrder low p)) i=p.getD i.val 0 := by
  change (AdjoinRoot.powerBasisAux' (modulus_lead low).2).repr (inOrder low p) i=_
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,reduced_poly _ _ length,coeff_value]

theorem word_eq (low p q : Word) (hp : p.length=low.length) (hq : q.length=low.length)
    (eq : inOrder low p=inOrder low q) : p=q := by
  apply List.ext_get (hp.trans hq.symm)
  intro n np nq
  have ni : n<(modulus low).natDegree := by simpa only [modulus_degree,←hp] using np
  have h := congrArg (fun z=>((AdjoinRoot.powerBasisAux' (modulus_lead low).2).equivFun z) ⟨n,ni⟩) eq
  simpa only [coordinate _ _ hp,coordinate _ _ hq,
    List.getD_eq_get p 0 ⟨n,np⟩,List.getD_eq_get q 0 ⟨n,nq⟩] using h

theorem divisible_order (low p : Word) (length : p.length=low.length) (q : ℤ) :
    divisible q p=true ↔ (q:AdjoinRoot (modulus low)) ∣ inOrder low p := by
  rw [HenselCertificate.coordinateDivisibility (modulus_lead low).2]
  simp only [divisible,List.all_eq_true,decide_eq_true_eq,coordinate _ _ length]
  constructor
  · intro h i
    have hi : i.val<p.length := by simpa only [length,←modulus_degree low] using i.isLt
    rw [List.getD_eq_get p 0 ⟨i.val,hi⟩]
    exact h _ (List.get_mem p ⟨i.val,hi⟩)
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    have hi : i.val<(modulus low).natDegree := by simpa only [modulus_degree,←length] using i.isLt
    simpa only [List.getD_eq_get p 0 i] using h ⟨i.val,hi⟩

end LiteralPublicOrder
set_option linter.hashCommand false in
#print axioms LiteralPublicOrder.multiply_order
set_option linter.hashCommand false in
#print axioms LiteralPublicOrder.divisible_order
