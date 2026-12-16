module

public import BitYReconstructResidue
public import BitYUniform
public import BitYFlagData

@[expose] public section

/-! Bounded residue operations used by reconstruction, with their
original source debits. The finite code is selected uniformly. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open BitPublicModularClock (unitTicks inverseRun natPowerRun)
open NativePrimeInstructionClock (gcdMeter gcd_value)
open MainInternalChildLoop (Outcome)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

def outcomeTree {n : ℕ} {X : Type} (enc : X → T) : Outcome n X → T
  | .failed => .pair (.tag 0) .nil
  | .row a => .pair (.tag 1) (.pair (enc a) .nil)
  | .factor d _ => .pair (.tag 2) (.pair (num d) (.pair .nil .nil))

theorem outcome_repr {n : ℕ} {X : Type} {R : Rel X} {enc : X → T}
    (rep : ∀ x,R x (enc x)) (x : Outcome n X) :
    BitYFlag.ROutcome n R x (outcomeTree enc x) := by
  cases x with
  | failed => exact ⟨rfl,trivial⟩
  | row a => exact ⟨rfl,rep a,trivial⟩
  | factor d hd => exact ⟨rfl,rfl,rfl,trivial⟩

structure ModInput where
  A : ℕ
  n : ℕ
  big : 1<n
  v : ZMod n
  e : ℕ

def ModInput.weight (s : ModInput) := s.A.size+s.n.size+s.e.size
def ModInput.tree (s : ModInput) : T :=
  .pair (num s.A) (.pair (num s.n) (.pair (residue s.n s.v) (num s.e)))

namespace ModInput

theorem clockArg : Num tree weight A := ⟨Small.scale.mono (fun s => by unfold weight; omega),Fast.input.left⟩
theorem modulusArg : Num tree weight n := ⟨Small.scale.mono (fun s => by unfold weight; omega),Fast.input.right.left⟩
theorem exponentArg : Num tree weight e := ⟨Small.scale.mono (fun s => by unfold weight; omega),Fast.input.right.right.right⟩
theorem ctx : Modulus tree weight n := ⟨big,modulusArg⟩
theorem residueArg : Coeff tree weight n v := ⟨Fast.input.right.right.left⟩

def gcd (s : ModInput) := (gcdMeter s.v.val s.n).1
def debit (s : ModInput) := ((gcdMeter s.v.val s.n).2+3)*unitTicks s.A s.n
def guardFrame (s : ModInput) := T.pair (num s.gcd) (num s.debit)

theorem guard_fast : Fast tree weight guardFrame := by
  let a := residueArg.val ctx
  have g : Num tree weight gcd := (a.gcd modulusArg).eq (fun s => (gcd_value s.v.val s.n).symm)
  have bill := (BitYProbeCount.gcd_fee a modulusArg).add (.const 3)
  exact g.fast.pair (bill.mul (BitYScalar.unit_fee clockArg modulusArg)).fast

theorem inverse_meter_fast : Fast tree weight (fun s => runTree (residue s.n) (inverseRun s.A s.v)) :=
  inverse_fast ctx residueArg clockArg

theorem power_meter_fast : Fast tree weight (fun s => runTree (residue s.n) (natPowerRun s.A s.v s.e)) := by
  exact BitYScalar.power_run ctx.pos clockArg modulusArg exponentArg residueArg.fast

end ModInput

def modInputs (A N V E : T) : T := .mk A (.mk N (.mk V E))
def inverseCode (A N V : T) : T := .app (.lam (BitYSeed.body ModInput.inverse_meter_fast)) (modInputs A N V (natural 0))
def natPowerCode (A N V E : T) : T := .app (.lam (BitYSeed.body ModInput.power_meter_fast)) (modInputs A N V E)
def guardHead (A N V : T) : T := .app (.lam (BitYSeed.body ModInput.guard_fast)) (modInputs A N V (natural 0))

def inverseWork (A N : ℕ) := (A.size+N.size+2)^BitYSeed.exp ModInput.inverse_meter_fast+6
def powerWork (A N e : ℕ) := (A.size+N.size+e.size+2)^BitYSeed.exp ModInput.power_meter_fast+5
def guardHeadWork (A N : ℕ) := (A.size+N.size+2)^BitYSeed.exp ModInput.guard_fast+6

theorem inverse_counted {A N V ρ : T} {a n i j k : ℕ} {v : ZMod n} (big : 1<n)
    (h : Within A ρ (num a) i) (hn : Within N ρ (num n) j) (hv : Within V ρ (residue n v) k) :
    Within (inverseCode A N V) ρ (runTree (residue n) (inverseRun a v)) (i+j+k+inverseWork a n) := by
  let task : ModInput := ⟨a,n,big,v,0⟩
  have packed : Within (modInputs A N V (natural 0)) ρ task.tree (i+(j+(k+1+1)+1)+1) :=
    Within.mk h (Within.mk hn (Within.mk hv Within.literal))
  have work := BitYSeed.priced ModInput.inverse_meter_fast task (.pair (BitYSeed.body ModInput.inverse_meter_fast) ρ)
  have out := Within.app Within.lam packed work
  exact out.mono (show _ ≤ i+j+k+inverseWork a n from by
    simp only [task,ModInput.weight,inverseWork,Nat.size_zero,Nat.add_zero]; omega)

theorem nat_power_counted {A N V E ρ : T} {a n e i j k l : ℕ} {v : ZMod n} (big : 1<n)
    (h : Within A ρ (num a) i) (hn : Within N ρ (num n) j)
    (hv : Within V ρ (residue n v) k) (he : Within E ρ (num e) l) :
    Within (natPowerCode A N V E) ρ (runTree (residue n) (natPowerRun a v e))
      (i+j+k+l+powerWork a n e) := by
  let task : ModInput := ⟨a,n,big,v,e⟩
  have packed : Within (modInputs A N V E) ρ task.tree (i+(j+(k+l+1)+1)+1) :=
    Within.mk h (Within.mk hn (Within.mk hv he))
  have work := BitYSeed.priced ModInput.power_meter_fast task (.pair (BitYSeed.body ModInput.power_meter_fast) ρ)
  exact (Within.app Within.lam packed work).mono (show _ ≤ i+j+k+l+powerWork a n e from by
    dsimp only [task,ModInput.weight,powerWork]; omega)

theorem guard_head_counted {A N V ρ : T} {a n i j k : ℕ} {v : ZMod n} (big : 1<n)
    (h : Within A ρ (num a) i) (hn : Within N ρ (num n) j) (hv : Within V ρ (residue n v) k) :
    Within (guardHead A N V) ρ (.pair (num (gcdMeter v.val n).1)
      (num (((gcdMeter v.val n).2+3)*unitTicks a n))) (i+j+k+guardHeadWork a n) := by
  let task : ModInput := ⟨a,n,big,v,0⟩
  have packed : Within (modInputs A N V (natural 0)) ρ task.tree (i+(j+(k+1+1)+1)+1) :=
    Within.mk h (Within.mk hn (Within.mk hv Within.literal))
  have work := BitYSeed.priced ModInput.guard_fast task (.pair (BitYSeed.body ModInput.guard_fast) ρ)
  exact (Within.app Within.lam packed work).mono (show _ ≤ i+j+k+guardHeadWork a n from by
    simp only [task,ModInput.weight,guardHeadWork,Nat.size_zero,Nat.add_zero]; omega)

end
end BitYReconstruct
