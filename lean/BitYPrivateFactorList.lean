module

public import BitYPrivateTree
public import BitYPreResidue

@[expose] public section

/-! Processing the certified factor lists emitted by a screen tree.
Append traverses the left spine and links the unchanged right tail. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Factors raise)

abbrev factorTree (p : ℕ × ℕ) : T := .pair (num p.1) (num p.2)

def factorsTree : Factors → T
  | [] => .nil
  | z::l => .pair (factorTree z) (factorsTree l)

def appendFactors : T :=
  let recCall := T.app (.snd .env) (.snd .arg)
  .branch .arg .outer (.mk (.fst .arg) recCall)

theorem append_factors_counted (x y : Factors) :
    Within appendFactors (.pair (factorsTree x) (.pair appendFactors (factorsTree y)))
      (factorsTree (x++y)) (14*x.length+7) := by
  induction x with
  | nil => exact (Within.no Within.arg Within.outer).mono (by decide)
  | cons z ts ih =>
    let ρ := T.pair (factorsTree (z::ts)) (.pair appendFactors (factorsTree y))
    have arg : Within .arg ρ (factorsTree (z::ts)) 2 := Within.arg
    have cl : Within (.snd .env) ρ (.pair appendFactors (factorsTree y)) 2 := Within.env.right
    refine (Within.yes arg (Within.mk arg.left (Within.app cl arg.right ih))).mono ?_
    rw [List.length_cons]
    omega

def raiseFactors : T :=
  let e := T.snd (.fst .arg)
  let p := T.fst (.fst .arg)
  let prod := T.app (.app mulCode e) .outer
  let tail := T.app (.snd .env) (.snd .arg)
  .branch .arg (.literal .nil) (.mk (.mk p prod) tail)

def factorWidth (T : ℕ) (f : Factors) : ℕ :=
  f.foldr (fun p w => (p.2.size*(64*T+60)+46)+w) 0

theorem raise_factors_counted (e : ℕ) (xs : Factors) :
    Within raiseFactors (.pair (factorsTree xs) (.pair raiseFactors (num e)))
      (factorsTree (raise e xs)) (factorWidth e.size xs+5) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp [factorWidth])
  | cons p ts ih =>
    let ρ := T.pair (factorsTree (p::ts)) (.pair raiseFactors (num e))
    have arg : Within .arg ρ (factorsTree (p::ts)) 2 := Within.arg
    have cl : Within (.snd .env) ρ (.pair raiseFactors (num e)) 2 := Within.env.right
    have size : Within (.snd (.fst .arg)) ρ (num p.2) 4 := arg.left.right
    have eRep : Within .outer ρ (num e) 3 := Within.outer
    refine (Within.yes arg (Within.mk (Within.mk arg.left.left (mul_apply size eRep))
      (Within.app cl arg.right ih))).mono ?_
    simp only [factorWidth,List.foldr_cons]
    omega

theorem factor_width_le (w e : ℕ) {xs : Factors} (width : ∀ p ∈ xs, p.2.size≤w) :
    factorWidth e xs≤xs.length*(w*(64*e+60)+46) := by
  induction xs with
  | nil => simp [factorWidth]
  | cons p tail ih =>
    have rest := ih fun q m => width q (List.mem_cons_of_mem _ m)
    have first := Nat.mul_le_mul_right (64*e+60) (width p (List.mem_cons_self ..))
    simp only [factorWidth,List.foldr_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at ⊢
    change List.foldr (fun p w => (p.2.size*(64*e+60)+46)+w) 0 tail≤_ at rest
    omega

end BitYPrivate
