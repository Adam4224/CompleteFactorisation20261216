module

public import BitYExact
public import BitYDegrees

@[expose] public section

/-! Fixed nonnegative rational constants, sums, products and ceilings.
The witnesses track the numerical sizes of numerator and denominator
as well as the work required to compute them. -/
namespace BitYSeed
open BitXCode BitYFeasible
set_option maxHeartbeats 2400000

variable {S : Type} {e : S → T} {w a b : S → ℕ} {f g : S → ℚ}

structure Bounded (e : S → T) (w a : S → ℕ) : Prop where
  num : Num e w a
  small : Small w a

theorem Bounded.const (n : ℕ) : Bounded e w (fun _ => n) := ⟨.const _,.const _⟩

theorem Bounded.add (x : Bounded e w a) (y : Bounded e w b) :
    Bounded e w (fun s => a s+b s) :=
  ⟨x.num.add y.num,x.small.add y.small⟩

theorem Bounded.mul (x : Bounded e w a) (y : Bounded e w b) :
    Bounded e w (fun s => a s*b s) :=
  ⟨x.num.mul y.num,x.small.mul y.small⟩

theorem Bounded.div (x : Bounded e w a) (y : Num e w b) :
    Bounded e w (fun s => a s / b s) :=
  ⟨x.num.div y,x.small.mono (fun _ => Nat.div_le_self _ _)⟩

theorem Bounded.sub (x : Bounded e w a) (y : Num e w b) :
    Bounded e w (fun s => a s - b s) :=
  ⟨x.num.sub y,x.small.mono (fun _ => Nat.sub_le _ _)⟩

theorem maximum (x : Num e w a) (y : Num e w b) : Num e w (fun s => max (a s) (b s)) :=
  (x.branch y y x).eq (fun _ => by split <;> omega)

theorem Bounded.max (x : Bounded e w a) (y : Bounded e w b) :
    Bounded e w (fun s => Max.max (a s) (b s)) :=
  ⟨maximum x.num y.num,x.small.max y.small⟩

theorem Bounded.power (x : Bounded e w a) : Num e w (fun s => 2^a s) :=
  (Num.const 2).pow x.num x.small

def Fraction (e : S → T) (w : S → ℕ) (f : S → ℚ) :=
  ∃ x y : S → ℕ, Bounded e w x ∧ Bounded e w y ∧
    (∀ s, 0 < y s) ∧ ∀ s, f s = (x s:ℚ)/y s

theorem Fraction.nat (x : Bounded e w a) : Fraction e w (fun s => (a s:ℚ)) :=
  ⟨a,fun _ => 1,x,.const _,fun _ => Nat.zero_lt_one,fun _ => by simp⟩

theorem Fraction.const (q : ℚ) (pos : 0 ≤ q) : Fraction e w (fun _ => q) := by
  have d : (0:ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have h : (q.num:ℚ) = q*q.den := (div_eq_iff d.ne').mp (Rat.num_div_den q)
  have p : (0:ℚ) ≤ q.num := h.symm ▸ mul_nonneg pos d.le
  have n : 0 ≤ q.num := by exact_mod_cast p
  refine ⟨fun _ => q.num.toNat,fun _ => q.den,.const _,.const _,fun _ => q.den_pos,fun _ => ?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg n,Rat.num_div_den]

theorem Fraction.add (x : Fraction e w f) (y : Fraction e w g) :
    Fraction e w (fun s => f s+g s) := by
  obtain ⟨a,b,ha,hb,p,u⟩ := x
  obtain ⟨c,d,hc,hd,q,v⟩ := y
  refine ⟨_,_,(ha.mul hd).add (hc.mul hb),hb.mul hd,fun s => Nat.mul_pos (p s) (q s),fun s => ?_⟩
  have pb := p s
  have pd := q s
  dsimp only
  rw [u,v]
  push_cast
  field_simp

theorem Fraction.mul (x : Fraction e w f) (y : Fraction e w g) :
    Fraction e w (fun s => f s*g s) := by
  obtain ⟨a,b,ha,hb,p,u⟩ := x
  obtain ⟨c,d,hc,hd,q,v⟩ := y
  refine ⟨_,_,ha.mul hc,hb.mul hd,fun s => Nat.mul_pos (p s) (q s),fun s => ?_⟩
  dsimp only
  rw [u,v,div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]

theorem Fraction.div (x : Fraction e w f) (q : ℚ) (pos : 0 ≤ q) :
    Fraction e w (fun s => f s/q) := by
  simp only [div_eq_mul_inv]
  exact x.mul (.const _ (inv_nonneg.mpr pos))

theorem Fraction.ceil (x : Fraction e w f) :
    Bounded e w (fun s => ⌈f s⌉₊) := by
  obtain ⟨a,b,ha,hb,p,u⟩ := x
  have eq : (fun s => ⌈f s⌉₊) = fun s => (a s+b s-1)/b s := by
    funext s
    rw [u,BitYParameters.rounded _ _ (p s)]
  rw [eq]
  exact ((ha.add hb).sub (.const 1)).div hb.num

end BitYSeed
