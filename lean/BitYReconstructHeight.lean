module

public import BitYReconstructHeightWidth
public import BitYVisits

@[expose] public section

/-! The search cap is the bit length of a positive natural height.
Zero degree returns one immediately, independently of the product. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord bound)
open BitPublicOrderClock (multiplyRun)
open BitPublicLiftClock (targetRun)
open BitArchiveProductCost (mass)
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
variable {M L P ρ : T} {low p : Word} {A B i j k : ℕ}

namespace Height

def exp (x n : T) := (powCode.app x).app n
def live :=
  let d := measureWord T.arg.fst
  let r := suc (massCode T.arg.fst)
  let x := suc (times (massCode T.arg.snd) (exp r d))
  sz (suc (times (times d x) (exp (suc r) d)))
def body := T.arg.fst.branch (natural 1) live

theorem live_run {D : ℕ} (hd : low.length ≤ D) (hp : p.length ≤ D)
    (pos : 0<low.length) (f : T) :
    Within live (.pair (.pair (wordTree low) (wordTree p)) f)
      (num (value low.length (mass low) (mass p)).size)
      (5000*unit D (value low.length (mass low) (mass p)).size) := by
  let H := (value low.length (mass low) (mass p)).size
  have h : Room low.length (mass low) (mass p) H := room pos _ _
  have arg := Within.arg (x:=T.pair (wordTree low) (wordTree p)) (f:=f)
  have d := word_length arg.left h.len
  have r := suc_small (mass_counted arg.left h.low) h.low
  have s := mass_counted arg.right h.seed
  have x := suc_small (times_small s (pow_apply r d) h.seed h.pow₁) h.mul
  have m := times_small d x h.len h.inc
  have y := pow_apply (suc_small r h.base) d
  have out := size_apply (suc_small (times_small m y h.times h.pow₂) h.out)
  have c₁ := pow_le hd h.pow₁
  have c₂ := pow_le hd h.pow₂
  have scan {n : ℕ} (hn : n≤D) : n*(95*H+70) ≤ 100*unit D H := by
    have e : 95*H+70 ≤ 100*(H+1)^2 := by nlinarith
    exact (Nat.mul_le_mul (hn.trans (show D≤D+1 by omega)) e).trans_eq (by unfold unit; ring)
  have a := scan hd
  have b := scan hp
  have c := Nat.mul_le_mul_left low.length (show 15*H+18 ≤ 95*H+70 by omega)
  have sq := Nat.le_mul_of_pos_left ((H+1)^2) (Nat.succ_pos D)
  change (H+1)^2 ≤ unit D H at sq
  have small : H*(64*H+60)+200*H+500 ≤ 500*unit D H := by nlinarith
  have e : (low.length*((mass p)*(mass low+1)^low.length+1)*
      (mass low+1+1)^low.length+1).size = H := rfl
  refine out.mono ?_
  rw [e]
  change _ ≤ 5000*unit D H
  omega

theorem body_run {D : ℕ} (hd : low.length ≤ D) (hp : p.length ≤ D) (f : T) :
    Within body (.pair (.pair (wordTree low) (wordTree p)) f)
      (num (bound low p+1).natAbs.size) (5000*unit D (bound low p+1).natAbs.size+5) := by
  rw [exact_height]
  cases low with
  | nil =>
    have z : (value 0 (mass []) (mass p)).size=1 := by
      rw [value,Nat.zero_mul,Nat.zero_mul,Nat.zero_add]
      decide
    rw [List.length_nil,z]
    exact (Within.no Within.arg.left .literal).mono (by omega)
  | cons a as =>
    exact (Within.yes Within.arg.left (live_run hd hp (Nat.succ_pos _) f)).mono (by omega)

end Height

def heightBudget (L P : T) := Height.body.lam.app (L.mk P)
def heightFee (A : ℕ) (low p : Word) := 128*(A+1)*(low.length+1)^3*((bound low p+1).natAbs.size+1)^2

theorem height_counted (A : ℕ) (lo : Within L ρ (wordTree low) j) (x : Within P ρ (wordTree p) k)
    (len : p.length ≤ low.length) :
    Within (heightBudget L P) ρ (num (bound low p+1).natAbs.size) (j+k+100*heightFee A low p) := by
  have z := Within.app Within.lam (Within.mk lo x)
    (Height.body_run le_rfl len (T.pair Height.body ρ))
  let H := (bound low p+1).natAbs.size
  have pos : 1 ≤ Height.unit low.length H := by unfold Height.unit; exact Nat.succ_le_of_lt (by positivity)
  have b : 128*Height.unit low.length H ≤ heightFee A low p := by
    unfold Height.unit heightFee
    rw [←Nat.mul_assoc]
    have d : low.length+1 ≤ (low.length+1)^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos low.length) (by decide : 1≤3)
    have u := Nat.le_mul_of_pos_right 128 (Nat.succ_pos A)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul u d)
  exact z.mono (by unfold H at *; omega)

theorem height_eval (lo : Eval L ρ (wordTree low)) (x : Eval P ρ (wordTree p)) :
    Eval (heightBudget L P) ρ (num (bound low p+1).natAbs.size) :=
  (Within.app Within.lam (Within.mk (exact_cost (BitYVisits.reached lo))
    (exact_cost (BitYVisits.reached x))) (Height.body_run (Nat.le_add_right low.length p.length)
      (Nat.le_add_left _ _) (T.pair Height.body ρ))).value

end BitYReconstruct
#print axioms BitYReconstruct.height_counted
#print axioms BitYReconstruct.height_eval
