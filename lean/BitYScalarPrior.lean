module

public import BitYLastPair
public import BitYScalarContinueFinal

@[expose] public section

noncomputable section
namespace BitYLast.Backend
open BitXCode BitYCost BitYSeedBuild
open BitXCode (index)
open BitYSetup (get)
open BitYSparseCode (idx push)
open BitYPre (add_apply mul_apply)
open BitYBackend (Rate Cost Final)
open BitYScalar (priorCharge total scalarAllowance)
open LiteralSelectedRows (absolute)
open BitPrivateInitializedSlot (raw)
open Filter
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
variable {k N : ℕ} {ρ u t ids : T}

def priorCode : T :=
  let add (x y : T) := T.app (.app addCode x) y
  let mul (x y : T) := T.app (.app mulCode x) y
  let inc (x : T) := add x (num 1).literal
  let n := sizeOfListBody.lam.app (index 5)
  let first := add (index 2) (T.arg.snd.lam.app (index 4))
  add first (mul (mul (mul (num 128).literal (inc (index 11))) (inc n)) (inc (index 3)))

def priorFactor (B : ℕ) := (15*B+16)+(B*(64*B+60)+1000*B+5000)

theorem prior_code {α : Type} {R : Rel α} {xs : List α} {f d n B : ℕ}
    (hi : RL R xs ids) (q : get ρ 5=ids) (zero : get ρ 11=num 0)
    (a : get ρ 2=num f) (b : get ρ 4=.pair u (num d)) (c : get ρ 3=num n)
    (h : f+d+128*(xs.length+1)*(n+1)≤B) :
    Within priorCode ρ (num (f+d+128*(xs.length+1)*(n+1))) (priorFactor B.size*(B+1)) := by
  have s : Within (T.arg.snd.lam.app (index 4)) ρ (num d) 15 :=
    Within.app .lam (idx 4 _ b) Within.arg.right
  have one := Within.literal (ρ:=ρ) (y:=num 1)
  have l := Within.app .lam (idx 5 _ (env:=ρ) q) (size_run hi ρ)
  have x := mul_apply (Within.literal (y:=num 128)) (add_apply (idx 11 _ zero) one)
  have y := mul_apply x (add_apply l one)
  have z := mul_apply y (add_apply (idx 3 _ c) one)
  have r := add_apply (add_apply (idx 2 _ a) s) z
  refine r.mono ?_
  let m := xs.length
  change f+d+128*(m+1)*(n+1)≤B at h
  have i := Nat.le_mul_of_pos_right (128*(m+1)) (show 0<n+1 by omega)
  have j := Nat.le_mul_of_pos_left (n+1) (show 0<128*(m+1) by positivity)
  have w {a : ℕ} (ha : a ≤ B) := Nat.size_le_size ha
  have hf := w (a:=f) (by omega)
  have hd := w (a:=d) (by omega)
  have hg := w (a:=f+d) (by omega)
  have hn := w (a:=n) (by omega)
  have hv := w (a:=n+1) (by omega)
  have hm := w (a:=m) (by omega)
  have hu := w (a:=m+1) (by omega)
  have hy := w (a:=128*(m+1)) (by omega)
  have hz := w (a:=128*(m+1)*(n+1)) (by omega)
  have scan := Nat.mul_le_mul (show m≤B+1 by omega) (show 15*m.size+16≤15*B.size+16 by omega)
  rw [Nat.mul_comm (B+1)] at scan
  have prod := Nat.mul_le_mul hy (show 64*(n+1).size+60≤64*B.size+60 by omega)
  have cap := Nat.le_mul_of_pos_right (B.size*(64*B.size+60)+1000*B.size+5000) (show 0<B+1 by omega)
  unfold priorFactor measure
  rw [Nat.add_mul (15*B.size+16)]
  simp only [show Nat.size 128=8 by decide,show Nat.size 1=1 by decide,
    show Nat.size 0=0 by decide,show 128*(0+1)=128 by decide]
  dsimp only [m] at *
  omega

end BitYLast.Backend
#print axioms BitYLast.Backend.prior_code
