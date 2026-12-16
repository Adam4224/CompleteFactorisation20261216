module

public import BitYReconstructDerivative

@[expose] public section

/-! The original magnitude sum, including the binary additions. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)
open BitArchiveProductCost (mass)

def massLoop : T :=
  .branch .arg (natural 0) (plus (absInt (.fst .arg)) (.app .self (.snd .arg)))

def massCode (P : T) := T.app (.lam massLoop) P

theorem mass_mem (p : Word) {a : ℤ} (ha : a∈p) : a.natAbs≤mass p := by
  induction p with
  | nil => cases ha
  | cons b p ih =>
    rcases List.mem_cons.mp ha with h|h
    · subst a
      exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem mass_nat (p : Word) : LiteralPublicSquare.mass p=(mass p:ℤ) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [LiteralPublicSquare.mass,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,←Int.natCast_natAbs]
    rfl

theorem mass_loop_counted (p : Word) (H : ℕ) (bound : (mass p).size≤H) (ρ : T) :
    Within massLoop (push (wordTree p) massLoop ρ) (num (mass p)) (p.length*(95*H+70)+4) := by
  induction p with
  | nil =>
    have h : Within massLoop (push (wordTree []) massLoop ρ) (num 0) 4 := Within.no Within.arg Within.literal
    simpa only [mass,List.length_nil,Nat.zero_mul,Nat.zero_add] using h
  | cons a p ih =>
    let e := push (wordTree (a::p)) massLoop ρ
    have tail : (mass p).size≤H := (Nat.size_le_size (Nat.le_add_left _ _)).trans bound
    have h₁ : a.natAbs.size≤H := (Nat.size_le_size (Nat.le_add_right _ _)).trans bound
    have x : Within (.fst .arg) e (integer a) 3 := Within.arg.left
    have xs : Within (.snd .arg) e (wordTree p) 3 := Within.arg.right
    have one := abs_int x
    have rest := Within.app Within.self xs (ih tail)
    have total := plus_small one rest h₁ tail
    have run := Within.yes (a:=natural 0) Within.arg total
    refine run.mono ?_
    rw [List.length_cons,Nat.succ_mul p.length]
    omega

theorem mass_counted {P ρ : T} {p : Word} {i H : ℕ} (h : Within P ρ (wordTree p) i)
    (bound : (mass p).size≤H) :
    Within (massCode P) ρ (num (mass p)) (i+p.length*(95*H+70)+6) :=
  (Within.app Within.lam h (mass_loop_counted p H bound ρ)).mono (by omega)

end BitYReconstruct
