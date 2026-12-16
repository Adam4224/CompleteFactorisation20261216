module

public import BitYReconstructKeyDenom
public import BitYReconstructEntry

@[expose] public section

/-! Resolve all rational key shapes, including the default branch for
a denominator outside the installed family. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open NativeMixedLedger (FieldSlot Family slotID)
open BitYFlag (Ready)
open BitYFamily (slot)
open BitYArithmetic (divCost_le)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {n k d W C i j l m : ℕ} {family : Family n k}
variable {f ρ N K F P D : T}
open FifthSignedSourceWord (RationalKey)
open LiteralPublicRational (code)
open BitYFeasible (Small)
variable {key : RationalKey}

def keyPrice (w : ℕ) := (w+1)*(159*w+192)+residueBasicCost w+54*w+200

theorem keyPrice_mono : Monotone keyPrice := by
  intro a b h
  unfold keyPrice residueBasicCost
  gcongr

theorem keyPrice_small : Small id keyPrice := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  unfold keyPrice residueBasicCost
  exact ((((w.add (.const 1)).mul (((Small.const 159).mul w).add (.const 192))).add
    ((Small.const 700).mul ((w.add (.const 1)).pow 2))).add
    ((Small.const 54).mul w)).add (.const 200)

namespace Key
def base := T.arg.fst.fst
def tag := T.arg.snd.fst
def data := T.arg.snd.snd
def cast (x : T) := (zmodNatCastCode.app base).app x
def resolve := tag.branch
  ((zmodNegCode.app base).app (cast (num 1).literal))
  (tag.snd.branch (cast data)
    (cast (denominator T.arg.fst.snd.fst T.arg.fst.snd.snd data)))
def frame (n k : ℕ) (f : T) (key : RationalKey) :=
  ((num n).pair ((num k).pair f)).pair (keyTree key)

theorem resolve_run (pos : 0<n) (hf : Ready family f C)
    (w : n.size+k.size+C+(code key).size ≤ W) (e : T) :
    Within resolve (.pair (frame n k f key) e) (residue n (family.keyResidue key))
      ((W+1)*(159*W+192)+residueBasicCost W+54*W+180) := by
  have arg := Within.arg (x:=frame n k f key) (f:=e)
  have hn : Within base (.pair (frame n k f key) e) (num n) 4 := arg.left.left
  have h : n.size≤W := by omega
  cases key with
  | sign =>
    have one := residue_cast_counted (a:=1) pos hn Within.literal
    rw [Nat.cast_one] at one
    have s := mod_neg_counted pos hn one
    have cap := divCost_le (m:=1) ((show (1:ℕ).size≤1 by decide).trans
      (show 1≤W+1 by omega)) h
    have b : residueBasicCost n.size ≤ residueBasicCost W := by unfold residueBasicCost; gcongr
    exact (Within.no arg.right.left s).mono (by omega)
  | prime p =>
    have b : p.size ≤ W := (Nat.size_le_size (Nat.right_le_pair 1 p)).trans
      (show (code (.prime p)).size ≤ W by omega)
    have cap := divCost_le (show p.size ≤ W+1 by omega) h
    have casted := residue_cast_counted (a:=p) pos hn arg.right.right
    exact (Within.yes arg.right.left (Within.no arg.right.left.right casted)).mono (by omega)
  | denominator d =>
    have b : d.size ≤ W := (Nat.size_le_size (Nat.right_le_pair 2 d)).trans
      (show (code (.denominator d)).size ≤ W by omega)
    obtain ⟨v,width⟩ := denominator_run (d:=d) hf arg.left.right.left arg.left.right.right arg.right.right
    have cap := divCost_le (width.trans (show C+1 ≤ W+1 by omega)) h
    have casted := residue_cast_counted pos hn v
    exact (Within.yes arg.right.left (Within.yes arg.right.left.right casted)).mono (by omega)
end Key

def keyResidueCode (N K F P : T) := Key.resolve.lam.app ((N.mk (K.mk F)).mk P)

theorem key_residue (pos : 0<n) (hf : Ready family f C) (hn : Within N ρ (num n) i)
    (hk : Within K ρ (num k) j) (hx : Within F ρ f l) (hp : Within P ρ (keyTree key) m) :
    Within (keyResidueCode N K F P) ρ (residue n (family.keyResidue key))
      (i+j+l+m+keyPrice (n.size+k.size+C+(code key).size)) :=
  (Within.app .lam (Within.mk (Within.mk hn (Within.mk hk hx)) hp)
    (Key.resolve_run (key:=key) pos hf le_rfl _)).mono (by unfold keyPrice; omega)

end BitYReconstruct
#print axioms BitYReconstruct.key_residue
