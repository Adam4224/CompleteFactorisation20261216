module

public import BitYReconstructRationalPrice

@[expose] public section

/-! Compose the encounter passes with the modular fold. The complete
input list is built once, including on a short-circuiting fold. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open NativeMixedLedger (Family)
open LiteralPublicRational (Entry sorted combine code)
open BitPublicBackendClock (keyWidths combineRun combine_value rationalRun)
open BitPublicRationalReserve (exponentMass)
open BitPublicModularClock (rationalFold)
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000
variable {A n k C B W i j l m u : ℕ} {family : Family n k}
variable {M N K F P ρ f : T} {xs : List Entry}

namespace Rational

abbrev Fold := T → T → T → T → T → T → T

def Receipt (fold : Fold) :=
  ∀ {A n k C B W i j l m u v : ℕ} {family : Family n k} {xs : List Entry}
    {M N K F P Z ρ f : T} {z : ZMod n} (_big : 1<n) (_ready : BitYFlag.Ready family f C)
    (_b : ∀ e ∈ xs,(code e.1).size ≤ W ∧ e.2.natAbs.size ≤ W)
    (_fit : (rationalFold A family.keyResidue xs z).2.size ≤ B),
    Within M ρ (num A) i → Within N ρ (num n) j → Within K ρ (num k) l →
    Within F ρ f m → Within P ρ (listTree entryTree xs) u → Within Z ρ (residue n z) v →
    Within (fold M N K F P Z) ρ (runTree (outcomeTree (residue n)) (rationalFold A family.keyResidue xs z))
      (i+j+l+m+u+v+rationalFoldWork (A.size+n.size+k.size+B+C+W+1)*((rationalFold A family.keyResidue xs z).2+1))

def after (fold : Fold) :=
  let ctx := T.outer.fst
  let body := fold ctx.fst ctx.snd.fst ctx.snd.snd.fst ctx.snd.snd.snd.fst T.arg.fst.fst (natural 1)
  billThree.lam.app (body.mk (T.arg.fst.snd.mk T.arg.snd))

def pre (fold : Fold) :=
  let P := T.arg.snd.snd.snd.snd
  (after fold).lam.app ((combineEntries T.arg.fst (sortEntries P)).mk (bill T.arg.fst P))

def main (fold : Fold) (M N K F P : T) :=
  (pre fold).lam.app (M.mk (N.mk (K.mk (F.mk P))))

theorem run {fold : Fold} (rule : Receipt fold) (big : 1<n) (ready : BitYFlag.Ready family f C)
    (keys : keyWidths xs ≤ W) (mass : (exponentMass xs).size ≤ W)
    (fit : (rationalRun A family.keyResidue xs).2.size ≤ B)
    (hm : Within M ρ (num A) i) (hn : Within N ρ (num n) j) (hk : Within K ρ (num k) l)
    (hf : Within F ρ f m) (hp : Within P ρ (listTree entryTree xs) u) :
    Within (main fold M N K F P) ρ (runTree (outcomeTree (residue n)) (rationalRun A family.keyResidue xs))
      (i+j+l+m+u+rationalWork (A.size+n.size+k.size+B+C+W+1)*((rationalRun A family.keyResidue xs).2+1)) := by
  let w := A.size+n.size+k.size+B+C+W+1
  have b : B ≤ w := by unfold w; omega
  have key := keys.trans (show W≤w by unfold w; omega)
  let merged := combineRun A (sorted xs)
  let val := rationalFold A family.keyResidue merged.1 1
  let fee := amount A xs
  let total := val.2+merged.2+fee
  have sm {t : ℕ} (h : t≤total) : t.size≤B := (Nat.size_le_size h).trans fit
  have sw {t : ℕ} (h : t≤total) : t.size≤w := (sm h).trans b
  have len : xs.length+1 ≤ fee := (room A xs).2.1
  let init := (num A).pair ((num n).pair ((num k).pair (f.pair (listTree entryTree xs))))
  let e := push init (pre fold) ρ
  have arg : Within T.arg e init 2 := Within.arg
  have entries := arg.right.right.right.right
  have sort := sort_counted entries key (sw (by unfold total; omega))
  have comb := combine_counted arg.left sort (sw (t:=merged.2) (by unfold total; omega))
  have paid := bill_counted arg.left entries key (sw (t:=fee) (by unfold total; omega))
  let wrap := (runTree (listTree entryTree) merged).pair (num fee)
  let ctx := push wrap (after fold) e
  have self : Within T.arg ctx wrap 2 := Within.arg
  have back : Within T.outer.fst ctx init 4 := Within.outer.left
  let _ : NeZero n := ⟨by omega⟩
  have one : Within (natural 1) ctx (residue n 1) 1 := by
    rw [residue_pos (by omega : 0<n),ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt big]
    exact .literal
  have z := rule big ready (group_bounds A keys mass)
    (sm (t:=val.2) (by unfold total; omega)) back.left back.right.left back.right.right.left
    back.right.right.right.left self.left.left one
  have final := bill_three (outcomeTree (residue n) val.1) ctx (a:=merged.2) (b:=val.2) (c:=fee)
    (B:=w) (sw (by unfold total; omega)) (sw (by unfold total; omega))
    (sw (by unfold total; omega)) (sw (by unfold total; omega))
  rw [Nat.add_comm merged.2 val.2] at final
  have finish := Within.app Within.lam (Within.mk z (Within.mk self.left.right self.right)) final
  have begin' := Within.app Within.lam (Within.mk comb paid) finish
  have packed := Within.mk hm (Within.mk hn (Within.mk hk (Within.mk hf hp)))
  have lim := cover w xs.length val.2 merged.2 fee len
  refine (Within.app .lam packed begin').mono ?_
  change _ ≤ i+j+l+m+u+rationalWork w*(val.2+merged.2+fee+1)
  dsimp only [val,merged,w] at lim ⊢
  omega

end Rational
end BitYReconstruct
#print axioms BitYReconstruct.Rational.run
