module

public import BitYReconstructLiftSupport

@[expose] public section

/-! The derivative reads the coefficient suffix in order and increments
one index. The omitted highest coefficient is the monic coefficient. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitYArithmetic (intMulCost)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def derivativeFrom (i : ℕ) : Word → Word
  | [] => [(i:ℤ)]
  | a::p => a*(i:ℤ)::derivativeFrom (i+1) p

theorem derivative_from_length (i : ℕ) (p : Word) : (derivativeFrom i p).length = p.length+1 := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => simp only [derivativeFrom,List.length_cons,ih]

theorem derivative_get (i : ℕ) (p : Word) (j : ℕ) :
    (derivativeFrom i p).getD j 0 = (p++[1]).getD j 0 * ((i:ℤ)+(j:ℤ)) := by
  induction p generalizing i j with
  | nil =>
    cases j with
    | zero => simp [derivativeFrom]
    | succ j => simp [derivativeFrom]
  | cons a p ih =>
    cases j with
    | zero => simp [derivativeFrom]
    | succ j =>
      simp only [derivativeFrom,List.cons_append,List.getD_cons_succ,ih,Nat.cast_succ]
      ring

theorem derivative_tail (a : ℤ) (p : Word) : derivativeWord (a::p)=derivativeFrom 1 p := by
  apply List.ext_getElem
  · simp only [derivativeWord,List.length_ofFn,List.length_cons,derivative_from_length]
  intro j h₁ h₂
  rw [←List.getD_eq_getElem _ 0 h₂,derivative_get 1 p j]
  simp only [derivativeWord,List.getElem_ofFn,List.cons_append,List.getD_cons_succ,Nat.cast_one,add_comm (1:ℤ)]

def natInt (E : T) := T.mk (.literal (.bit false)) E

theorem nat_int {E ρ : T} {i n : ℕ} (h : Within E ρ (num n) i) :
    Within (natInt E) ρ (integer (n:ℤ)) (i+2) :=
  (Within.mk Within.literal h).mono (by omega)

def derivativeLoop : T :=
  let i := T.fst .arg
  let p := T.snd .arg
  .branch p (.mk (natInt i) (.literal .nil))
    (.mk (mulInt (.fst p) (natInt i)) (.app .self (.mk (suc i) (.snd p))))

def derivativeEntry : T :=
  .branch .arg (.literal .nil) (.app (.lam derivativeLoop) (.mk (natural 1) (.snd .arg)))

def derivativeCode (P : T) : T := .app (.lam derivativeEntry) P

def derivativeVisit (U V : ℕ) := intMulCost U V+15*V+35

theorem derivative_loop_counted (p : Word) (i U V : ℕ) (ρ : T)
    (coeff : ∀ a∈p,a.natAbs.size≤U)
    (counter : (i+p.length).size≤V) :
    Within derivativeLoop (push (.pair (num i) (wordTree p)) derivativeLoop ρ)
      (wordTree (derivativeFrom i p)) (p.length*derivativeVisit U V+15) := by
  induction p generalizing i with
  | nil => exact (Within.no Within.arg.right
      (Within.mk (nat_int Within.arg.left) Within.literal)).mono (by simp)
  | cons a p ih =>
    let e := push (.pair (num i) (wordTree (a::p))) derivativeLoop ρ
    have hi : Within (.fst .arg) e (num i) 3 := Within.arg.left
    have ha : Within (.fst (.snd .arg)) e (integer a) 4 := Within.arg.right.left
    have hp : Within (.snd (.snd .arg)) e (wordTree p) 4 := Within.arg.right.right
    have hs : i.size≤V := (Nat.size_le_size (Nat.le_add_right _ _)).trans counter
    have cn : (i+1+p.length).size≤V := by
      rwa [show i+1+p.length=i+(a::p).length by simp only [List.length_cons]; omega]
    have q := ih (i+1) (fun b h=>coeff b (List.mem_cons_of_mem _ h)) cn
    have tail := Within.app Within.self (Within.mk (suc_small hi hs) hp) q
    have prod := mul_int ha (nat_int hi)
    have cap : intMulCost a.natAbs.size (i:ℤ).natAbs.size ≤ intMulCost U V := by
      rw [Int.natAbs_natCast]
      have w := coeff a List.mem_cons_self
      unfold intMulCost
      gcongr
    have op := Within.yes (a:=.mk (natInt (.fst .arg)) (.literal .nil)) Within.arg.right
      (Within.mk prod tail)
    exact op.mono (by
      simp only [List.length_cons,Nat.succ_mul]
      unfold derivativeVisit
      omega)

theorem derivative_counted {P ρ : T} {p : Word} {i U V : ℕ} (h : Within P ρ (wordTree p) i)
    (coeff : ∀ a∈p,a.natAbs.size≤U) (counter : p.length.size≤V) :
    Within (derivativeCode P) ρ (wordTree (derivativeWord p)) (i+p.length*derivativeVisit U V+30) := by
  cases p with
  | nil =>
    exact (Within.app Within.lam h (Within.no Within.arg Within.literal)).mono (by
      simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]; omega)
  | cons a p =>
    have cn : (1+p.length).size≤V := by simpa only [List.length_cons,Nat.add_comm] using counter
    have loop := derivative_loop_counted p 1 U V (push (wordTree (a::p)) derivativeEntry ρ)
      (fun b h=>coeff b (List.mem_cons_of_mem _ h)) cn
    have work := Within.app Within.lam (Within.mk (Within.literal (y:=num 1)) Within.arg.right) loop
    rw [derivative_tail]
    exact (Within.app Within.lam h (Within.yes (a:=.literal .nil) Within.arg work)).mono (by
      simp only [List.length_cons,Nat.succ_mul]
      omega)

end BitYReconstruct
