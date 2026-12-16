module

public import EllipticGaussRootForms
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Astra 6.2. The actual primitive-representation coefficients are
multiplicative after normalizing the parity residue, including at two. -/

noncomputable section
namespace EllipticKroneckerRoots
open EllipticGaussRootForms
set_option maxHeartbeats 3300000

def parity (Δ : ℤ) : ℤ := Δ%2

def constant (Δ : ℤ) : ℤ := (parity Δ^2-Δ)/4

def evaluate {R : Type*} [Ring R] (Δ : ℤ) (x : R) : R :=
  x^2+(parity Δ:R)*x+(constant Δ:R)

theorem parity_range (Δ : ℤ) : 0≤parity Δ ∧ parity Δ<2 :=
  ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

theorem eval_identity {Δ : ℤ} (disc : Δ%4=0 ∨ Δ%4=1) (x : ℤ) :
    4*evaluate Δ x=(2*x+parity Δ)^2-Δ := by
  have d : (4:ℤ)∣parity Δ^2-Δ := by
    unfold parity
    rcases disc with z|o
    · have p : Δ%2=0 := by omega
      rw [p,zero_pow (by decide : (2:ℕ)≠0),zero_sub]
      omega
    · have p : Δ%2=1 := by omega
      rw [p,one_pow]
      omega
  have c := Int.ediv_mul_cancel d
  change (constant Δ)*4=parity Δ^2-Δ at c
  change 4*(x^2+(parity Δ)*x+constant Δ)=(2*x+parity Δ)^2-Δ
  nlinarith only [c]

theorem eval_map {R S : Type*} [Ring R] [Ring S] (f : R→+*S) (Δ : ℤ) (x : R) :
    f (evaluate Δ x)=evaluate Δ (f x) := by simp [evaluate,map_add,map_mul,map_pow]

def ModRoots (Δ : ℤ) (n : ℕ) := {x : ZMod n // evaluate Δ x=0}

private theorem squareParity (b : ℤ) : b^2%2=b%2 := by
  rw [pow_two,Int.mul_emod]
  obtain ⟨lo,hi⟩ := parity_range b
  unfold parity at lo hi
  interval_cases b%2 <;> decide

theorem rootParity {Δ n : ℤ} (r : Root Δ n) : r.1%2=parity Δ := by
  obtain ⟨h,e⟩ := r.2.2.2
  have a : r.1^2=Δ+2*(2*n*h) := by linarith only [e]
  rw [←squareParity,a,Int.add_mul_emod_self_left]
  rfl

def integerRoots (Δ : ℤ) (n : ℕ) :=
  {x : ℤ // 0≤x ∧ x<(n:ℤ) ∧ (n:ℤ)∣evaluate Δ x}

def affineRootEquiv {Δ : ℤ} (disc : Δ%4=0 ∨ Δ%4=1) (n : ℕ) :
    Root Δ (n:ℤ) ≃ integerRoots Δ n where
  toFun r := by
    let x := (r.1-parity Δ)/2
    have d : (2:ℤ)∣r.1-parity Δ := by have := rootParity r; omega
    have ce := Int.ediv_mul_cancel d
    change x*2=r.1-parity Δ at ce
    have e : 2*x+parity Δ=r.1 := by omega
    have intEq := eval_identity disc x
    rw [e] at intEq
    have p := parity_range Δ
    refine ⟨x,by have := r.2.1; omega,by have := r.2.2.1; omega,?_⟩
    obtain ⟨w,ww⟩ := r.2.2.2
    exact ⟨w,by nlinarith only [intEq,ww]⟩
  invFun w := by
    let b := 2*w.1+parity Δ
    have p := parity_range Δ
    have lo : 0≤b := by have := w.2.1; dsimp [b]; omega
    have hi : b<2*(n:ℤ) := by have := w.2.2.1; dsimp [b]; omega
    refine ⟨b,lo,hi,?_⟩
    obtain ⟨q,e⟩ := w.2.2.2
    refine ⟨q,?_⟩
    have y := eval_identity disc w.1
    rw [e] at y
    change (2*w.1+parity Δ)^2-Δ=4*(n:ℤ)*q
    nlinarith only [y]
  left_inv r := by
    apply Subtype.ext
    change 2*((r.1-parity Δ)/2)+parity Δ=r.1
    have := rootParity r
    omega
  right_inv w := by
    apply Subtype.ext
    change (2*w.1+parity Δ-parity Δ)/2=w.1
    omega

def modularEquiv {Δ : ℤ} (n : ℕ) [NeZero n] : integerRoots Δ n ≃ ModRoots Δ n where
  toFun x := by
    refine ⟨(x.1:ZMod n),?_⟩
    have ex := (ZMod.intCast_zmod_eq_zero_iff_dvd (evaluate Δ x.1) n).mpr x.2.2.2
    change (Int.castRingHom (ZMod n)) (evaluate Δ x.1)=0 at ex
    rw [eval_map] at ex
    exact ex
  invFun x := by
    refine ⟨(x.1.val:ℤ),Int.natCast_nonneg _,by exact_mod_cast x.1.val_lt,?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    change (Int.castRingHom (ZMod n)) (evaluate Δ (x.1.val:ℤ))=0
    rw [eval_map]
    change evaluate Δ (((x.1.val:ℤ):ZMod n))=0
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using x.2
  left_inv x := by
    apply Subtype.ext
    change ((x.1:ZMod n).val:ℤ)=x.1
    exact (ZMod.val_intCast x.1).trans (Int.emod_eq_of_lt x.2.1 x.2.2.1)
  right_inv x := by
    apply Subtype.ext
    change (((x.1.val:ℤ):ZMod n))=x.1
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem actualRootCard {Δ : ℤ} (disc : Δ%4=0 ∨ Δ%4=1) (n : ℕ) [NeZero n] :
    Nat.card (Root Δ (n:ℤ))=Nat.card (ModRoots Δ n) :=
  Nat.card_congr ((affineRootEquiv disc n).trans (modularEquiv n))

def crt (Δ : ℤ) {m n : ℕ} (cop : m.Coprime n) :
    ModRoots Δ (m*n) ≃ ModRoots Δ m × ModRoots Δ n := by
  let e := ZMod.chineseRemainder cop
  have poly (x : ZMod (m*n)) :
      evaluate Δ x=0 ↔ evaluate Δ (e x).1=0 ∧ evaluate Δ (e x).2=0 := by
    constructor
    · intro p
      have h := congrArg e p
      change e.toRingHom (evaluate Δ x)=e 0 at h
      rw [eval_map e.toRingHom,e.map_zero] at h
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · rintro ⟨l,r⟩
      apply e.injective
      change e.toRingHom (evaluate Δ x)=e 0
      rw [eval_map e.toRingHom,e.map_zero]
      exact Prod.ext l r
  refine ⟨fun x=>⟨⟨(e x.1).1,((poly x.1).mp x.2).1⟩,⟨(e x.1).2,((poly x.1).mp x.2).2⟩⟩,
    fun y=>⟨e.symm (y.1.1,y.2.1),(poly _).mpr (by rw [e.apply_symm_apply]; exact ⟨y.1.2,y.2.2⟩)⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  · intro y
    have eq := e.apply_symm_apply (y.1.1,y.2.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

def coefficient (Δ : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n=>if n=0 then 0 else (Nat.card (ModRoots Δ n):ℂ),by simp⟩

theorem mulCoefficient (Δ : ℤ) : (coefficient Δ).IsMultiplicative := by
  constructor
  · have r : Nat.card (ModRoots Δ 1)=1 := by
      let f : ModRoots Δ 1 ≃ Unit :=
        ⟨fun _=>(),fun _=>⟨0,Subsingleton.elim _ _⟩,
          fun x=>Subtype.ext (Subsingleton.elim _ _),fun x=>by cases x;rfl⟩
      rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_unit]
    change (if (1:ℕ)=0 then 0 else (Nat.card (ModRoots Δ 1):ℂ))=1
    simp [r]
  · intro a b h
    by_cases a0 : a=0
    · subst a
      simp [coefficient]
    by_cases b0 : b=0
    · subst b
      simp [coefficient]
    have e := Nat.card_congr (crt Δ h)
    rw [Nat.card_prod] at e
    change (if a*b=0 then 0 else (Nat.card (ModRoots Δ (a*b)):ℂ))=
      (if a=0 then 0 else (Nat.card (ModRoots Δ a):ℂ))*(if b=0 then 0 else (Nat.card (ModRoots Δ b):ℂ))
    simp [a0,b0,e]

end EllipticKroneckerRoots

#print axioms EllipticKroneckerRoots.actualRootCard
#print axioms EllipticKroneckerRoots.mulCoefficient
