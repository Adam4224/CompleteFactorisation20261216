module

public import BitYPreDenseOps

@[expose] public section

/-! Count subtraction and schoolbook multiplication of dense residue lists. -/
namespace BitYPre

open BitXCode BitYCost BitCantorDenseCoefficients
set_option maxRecDepth 12000

abbrev productFrame (x b ρ : T) : T := .pair x (.pair b ρ)

def denseSubCode : T := .lam (.lam (.lam (.app (.app (.app denseAddCode (index 2)) (index 1))
  (.app (.app denseNegCode (index 2)) (index 0)))))

theorem dense_sub_counted {N A B ρ : T} {n i j k : ℕ} {a b : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j)
    (hb : Within B ρ (denseTree b) k) :
    Within (.app (.app (.app denseSubCode N) A) B) ρ (denseTree (sub a b))
      (i+j+k+(a.length+b.length)*denseUnitCost n+110) := by
  let body := T.app (.app (.app denseAddCode (index 2)) (index 1)) (.app (.app denseNegCode (index 2)) (index 0))
  let env := productFrame (denseTree b) body (productFrame (denseTree a) (.lam body) (productFrame (num n) (.lam (.lam body)) ρ))
  have inN : Within (index 2) env (num n) 6 := indexed 2 rfl
  have inA : Within (index 1) env (denseTree a) 4 := indexed 1 rfl
  have inB : Within (index 0) env (denseTree b) 2 := indexed 0 rfl
  have run := dense_add_counted pos inN inA (dense_neg_counted pos inN inB)
  exact (Within.app (Within.app (Within.app Within.lam hn Within.lam) ha Within.lam) hb run).mono (by rw [Nat.add_mul]; omega)

def denseMulLoop : T :=
  let n := T.fst .outer
  let b := T.fst (.snd .outer)
  let zero := T.snd (.snd .outer)
  let scaled := T.app (.app (.app denseScaleCode n) (.fst .arg)) b
  let tail := T.mk zero (.app .self (.snd .arg))
  .branch .arg (.literal .nil) (.app (.app (.app denseAddCode n) scaled) tail)

def denseMulCode : T := .lam (.lam (.lam (.app (.mk (.literal denseMulLoop) (.mk (index 2)
  (.mk (index 0) (.app (.app zmodNatCastCode (index 2)) (.literal (num 0)))))) (index 1))))

def denseMulRound (n w : ℕ) : ℕ := 2*w*denseUnitCost n+120

theorem dense_mul_body {n : ℕ} (pos : 0<n) (a b : Dense (ZMod n)) :
    Within denseMulLoop (productFrame (denseTree a) denseMulLoop (.pair (num n) (.pair (denseTree b) (residue n 0))))
      (denseTree (mul a b)) (a.length*denseMulRound n b.length+4) := by
  induction a with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons x a ih =>
    let env := productFrame (denseTree (x::a)) denseMulLoop (.pair (num n) (.pair (denseTree b) (residue n 0)))
    have hn : Within (.fst .outer) env (num n) 4 := Within.outer.left
    have hx : Within (.fst .arg) env (residue n x) 3 := Within.arg.left
    have hb : Within (.fst (.snd .outer)) env (denseTree b) 5 := Within.outer.right.left
    have recurse := Within.app (Within.self : Within .self env _ 2)
      (Within.arg.right : Within (.snd .arg) env (denseTree a) 3) ih
    have zero : Within (.snd (.snd .outer)) env (residue n 0) 5 := Within.outer.right.right
    have tail := Within.mk zero recurse
    have step := Within.yes (a := .literal .nil) (Within.arg : Within .arg env (denseTree (x::a)) 2)
      (dense_add_counted (b := 0::mul a b) pos hn (dense_scale_counted pos hn hx hb) tail)
    exact step.mono (by
      have len : (scale x b).length=b.length := by simp [scale]
      rw [List.length_cons,Nat.succ_mul,len]
      unfold denseMulRound
      rw [Nat.mul_assoc]
      omega)

theorem dense_mul_counted {N A B ρ : T} {n i j k : ℕ} {a b : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j)
    (hb : Within B ρ (denseTree b) k) :
    Within (.app (.app (.app denseMulCode N) A) B) ρ (denseTree (mul a b))
      (i+j+k+a.length*denseMulRound n b.length+90) := by
  let cap := T.mk (index 2) (.mk (index 0) (.app (.app zmodNatCastCode (index 2)) (.literal (num 0))))
  let body := T.app (.mk (.literal denseMulLoop) cap) (index 1)
  let env := productFrame (denseTree b) body (productFrame (denseTree a) (.lam body) (productFrame (num n) (.lam (.lam body)) ρ))
  have inN : Within (index 2) env (num n) 6 := indexed 2 rfl
  have inA : Within (index 1) env (denseTree a) 4 := indexed 1 rfl
  have inB : Within (index 0) env (denseTree b) 2 := indexed 0 rfl
  have zero : Within (.app (.app zmodNatCastCode (index 2)) (.literal (num 0))) env (residue n 0) 57 := by
    simpa only [Nat.cast_zero,BitYArithmetic.divCost,Nat.size_zero,Nat.zero_mul,Nat.add_zero] using
      residue_cast_counted pos inN (Within.literal (y := num 0))
  have run := Within.app (Within.mk (Within.literal (y := denseMulLoop)) (Within.mk inN (Within.mk inB zero)))
    inA (dense_mul_body pos a b)
  exact (Within.app (Within.app (Within.app Within.lam hn Within.lam) ha Within.lam) hb run).mono (by omega)

end BitYPre
