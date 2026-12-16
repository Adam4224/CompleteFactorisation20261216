module

public import BitYReconstructModMeter
public import BitYReconstructWordSupport

@[expose] public section

/-! Decode the signed exponent. A negative exponent calls the inverse
once, raises that result to the successor exponent and adds the
two numerical debits. No unit hypothesis is needed at this layer. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open BitPublicModularClock (inverseRun natPowerRun powerRun)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def signedPowerWork (w : ℕ) :=
  (w+2)^BitYSeed.exp ModInput.inverse_meter_fast+
  (w+2)^BitYSeed.exp ModInput.power_meter_fast+200*w+250

theorem signedPowerWork_mono : Monotone signedPowerWork := by
  intro a b h
  unfold signedPowerWork
  gcongr

theorem signedPowerWork_small : Small id signedPowerWork := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  have x := w.add (.const 2)
  exact (((x.pow _).add (x.pow _)).add ((Small.const 200).mul w)).add (.const 250)

def powerInverse :=
  billThree.lam.app ((natPowerCode T.arg.snd.fst T.arg.snd.snd.fst T.arg.fst.fst
    T.arg.snd.snd.snd).mk (T.arg.fst.snd.mk (natural 0)))

def signedPowerBody :=
  let M := T.arg.fst
  let N := T.arg.snd.fst
  let V := T.arg.snd.snd.fst
  let E := T.arg.snd.snd.snd
  E.fst.branch (natPowerCode M N V E.snd)
    (powerInverse.lam.app ((inverseCode M N V).mk (M.mk (N.mk (suc E.snd)))))

def signedPowerCode (A N V E : T) := signedPowerBody.lam.app (modInputs A N V E)

private theorem power_room (a n e B : ℕ) :
    powerWork a n e + inverseWork a n + 15*e.size + 160*B + 210 ≤
      signedPowerWork (a.size+n.size+e.size+B) := by
  have l : (a.size+n.size+2)^BitYSeed.exp ModInput.inverse_meter_fast ≤
      (a.size+n.size+e.size+B+2)^BitYSeed.exp ModInput.inverse_meter_fast := Nat.pow_le_pow_left (by omega) _
  have r : (a.size+n.size+e.size+2)^BitYSeed.exp ModInput.power_meter_fast ≤
      (a.size+n.size+e.size+B+2)^BitYSeed.exp ModInput.power_meter_fast := Nat.pow_le_pow_left (by omega) _
  unfold powerWork inverseWork signedPowerWork
  omega

theorem signed_power_counted {A N V E ρ : T} {a n i j k l B : ℕ} {v : ZMod n} {e : ℤ}
    (big : 1<n) (h : Within A ρ (num a) i) (hn : Within N ρ (num n) j)
    (hv : Within V ρ (residue n v) k) (he : Within E ρ (integer e) l)
    (fit : (powerRun a v e).2.size≤B) :
    Within (signedPowerCode A N V E) ρ (runTree (residue n) (powerRun a v e))
      (i+j+k+l+signedPowerWork (a.size+n.size+e.natAbs.size+B)) := by
  have pack := Within.mk h (Within.mk hn (Within.mk hv he))
  have arg := Within.arg (x:=T.pair (num a) (.pair (num n) (.pair (residue n v) (integer e))))
    (f:=.pair signedPowerBody ρ)
  have am := arg.left
  have nm := arg.right.left
  have vm := arg.right.right.left
  have em := arg.right.right.right
  cases e with
  | ofNat e =>
    have price := power_room a n e B
    have pay := nat_power_counted (e:=e) big am nm vm em.right
    exact (Within.app Within.lam pack (Within.no em.left pay)).mono (by
      change _ ≤ i+j+k+l+signedPowerWork (a.size+n.size+e.size+B)
      omega)
  | negSucc e =>
    let inv := inverseRun a v
    let pow := natPowerRun a inv.1 (e+1)
    let cap := T.pair ((num a).pair ((num n).pair ((residue n v).pair (integer (.negSucc e)))))
      (.pair signedPowerBody ρ)
    let ctx := push ((runTree (residue n) inv).pair
      ((num a).pair ((num n).pair (num (e+1))))) powerInverse cap
    have frame : Within T.arg ctx ((runTree (residue n) inv).pair
        ((num a).pair ((num n).pair (num (e+1))))) 2 := Within.arg
    have pre := inverse_counted big am nm vm
    have inc := succ_apply (n:=e) em.right
    have p := nat_power_counted big frame.right.left frame.right.right.left frame.left.left frame.right.right.right
    have fit' : (inv.2+pow.2).size ≤ B := fit
    have bill := bill_three (residue n pow.1) ctx (a:=inv.2) (b:=pow.2) (c:=0)
      ((Nat.size_le_size (Nat.le_add_right _ _)).trans fit')
      ((Nat.size_le_size (Nat.le_add_left _ _)).trans fit')
      (by simp) fit'
    have q := Within.app Within.lam (Within.mk p (Within.mk frame.left.right
      (Within.literal (y:=num 0)))) bill
    rw [Nat.add_zero (inv.2+pow.2)] at q
    have t := Within.app Within.lam (Within.mk pre (Within.mk am (Within.mk nm inc))) q
    have price := power_room a n (e+1) B
    have le : e.size ≤ (e+1).size := Nat.size_le_size (Nat.le_succ e)
    exact (Within.app Within.lam pack (Within.yes em.left t)).mono (by
      change _ ≤ i+j+k+l+signedPowerWork (a.size+n.size+(e+1).size+B)
      omega)

end BitYReconstruct
#print axioms BitYReconstruct.signed_power_counted
