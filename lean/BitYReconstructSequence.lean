module

public import BitYReconstructLists

@[expose] public section

/-! Strict sequential bindings and their visit accounting. Each binding
extends the environment, allowing later projections to reuse its value. -/
namespace BitYReconstruct
open BitXCode BitYCost

variable {p finish ρ σ x y current outer body arg : T} {ps : List T} {i j k n : ℕ}

def sequence : List T → T → T
  | [], finish => finish
  | p::ps, finish => .app (.lam (sequence ps finish)) p

def previous : ℕ → T
  | 0 => .env
  | n+1 => .snd (.snd (previous n))

def register (n : ℕ) : T := .fst (previous n)

inductive Binds : (code : List T) → (finish : T) → (initial final : T) → (bill : ℕ) → Prop where
  | nil {finish ρ : T} : Binds [] finish ρ ρ 0
  | cons {p finish ρ σ x : T} {ps : List T} {i j : ℕ} (value : Within p ρ x i)
      (rest : Binds ps finish (push x (sequence ps finish) ρ) σ j) :
      Binds (p::ps) finish ρ σ (i+j+2)

theorem Binds.run (h : Binds ps finish ρ σ k) (out : Within finish σ y i) :
    Within (sequence ps finish) ρ y (k+i) := by
  induction h with
  | nil => simpa only [sequence, Nat.zero_add] using out
  | cons value rest ih =>
    exact (Within.app Within.lam value (ih out)).mono (by omega)

inductive Ancestor (current : T) : T → ℕ → Prop where
  | here : Ancestor current current 0
  | above {arg body outer : T} {n : ℕ} (h : Ancestor current (.pair arg (.pair body outer)) n) :
      Ancestor current outer (n+1)

theorem Ancestor.read (h : Ancestor current outer n) :
    Within (previous n) current outer (2*n+1) := by
  induction h with
  | here => exact Within.env
  | above h ih => exact ih.right.right.mono (by omega)

theorem Ancestor.reg (h : Ancestor current (.pair x y) n) :
    Within (register n) current x (2*n+2) := h.read.left

def sumCode : List T → T
  | [] => natural 0
  | p::ps => plus p (sumCode ps)

inductive Reads (ρ : T) : List T → ℕ → ℕ → Prop where
  | nil : Reads ρ [] 0 1
  | cons {a b i j : ℕ} {p : T} {ps : List T} (value : Within p ρ (num a) i)
      (rest : Reads ρ ps b j) : Reads ρ (p::ps) (a+b) (i+j)

theorem Reads.run {B total : ℕ} (h : Reads ρ ps total k) (fit : total.size≤B) :
    Within (sumCode ps) ρ (num total) (k+ps.length*(80*B+24)) := by
  induction h with
  | nil => simpa only [sumCode,natural,List.length_nil,Nat.zero_mul,Nat.add_zero] using
      (Within.literal (ρ:=ρ) (y:=num 0))
  | @cons a b _ _ _ _ value rest ih =>
    have ha := (Nat.size_le_size (Nat.le_add_right a b)).trans fit
    have hb := (Nat.size_le_size (Nat.le_add_left b a)).trans fit
    refine (plus_small value (ih hb) ha hb).mono ?_
    simp only [List.length_cons,Nat.succ_mul]
    omega

end BitYReconstruct
