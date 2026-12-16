module

public import BitYLocalPrimeRoot

@[expose] public section

/-! Charge the option elimination and the direct square check in
the odd prime base-root calculation. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Base
variable [Fact p.Prime] {α β : ZMod p}

noncomputable def code := YPrograms.code.KalaiTonelli.baseRoot
noncomputable def body := (T.right^[4]) code
noncomputable def check := body.right.right.right
theorem body_eq : code = curry 4 body := rfl

def fee (W : ℕ) := PrimeRoot.fee W+8*unitCost W+1000

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) :=
  ((PrimeRoot.fee_rate h).add ((Rate.c 8).left (unit_rate h))).add (Rate.c 1000)

theorem verify (hp : p.size ≤ W) (hd : D.natAbs.size ≤ W)
    (ctx : Spot ρ 4 (num p)) (d : Spot ρ 2 (integer D)) (b : Spot ρ 0 (residue p β)) :
    ∃ x : Option (ZMod p), Within check ρ (Search.opt x) (5*unitCost W+350) := by
  have pos := (Fact.out : p.Prime).pos
  have two := (Nat.size_le_size (Fact.out : p.Prime).two_le).trans hp
  have s := modPower pos (relax hp) (relax two) ctx.atIndex Within.literal b.atIndex
  have c := zCast (relax hp) (relax hd) ctx.atIndex d.atIndex
  have g := equal pos (relax hp) ctx.atIndex s c
  by_cases h : β^2 = (D : ZMod p)
  · rw [decide_eq_true h] at g
    have z := within_eval% check at ρ using [g,idx 1 (residue p β) (env:=push .nil ((T.arg.mk T.nil.literal).lam.app ((T.outer.fst.lam.lam.app (index 1)).app T.nil.literal)) ρ) b.next]
    exact ⟨some β,z.mono (by omega)⟩
  · rw [decide_eq_false h] at g
    have z := within_eval% check at ρ using [g]
    exact ⟨none,z.mono (by omega)⟩

theorem go (hp : p.size ≤ W) (hd : D.natAbs.size ≤ W) (α : ZMod p) (ρ : T) :
    ∃ x : Option (ZMod p), Within body (put [num p,.nil,integer D,residue p α] code ρ)
      (Search.opt x) (fee W-30) := by
  let e := put [num p,.nil,integer D,residue p α] code ρ
  have h := idx 3 (num p) (env:=e) rfl
  have d := zCast (relax hp) (relax hd) h (idx 1 (integer D) (env:=e) rfl)
  obtain ⟨o,y⟩ := PrimeRoot.run hp h Within.literal d (idx 0 (residue p α) (env:=e) rfl)
  cases o with
  | none =>
    have z := within_eval% body at e using [y]
    exact ⟨none,z.mono (by unfold fee; omega)⟩
  | some β =>
    obtain ⟨out,c⟩ := verify (ρ:=push (residue p β) check e) (β:=β) hp hd rfl rfl rfl
    have z := within_eval% body at e using [y,c]
    exact ⟨out,z.mono (by unfold fee; omega)⟩

theorem run (hp : p.size ≤ W) (hd : D.natAbs.size ≤ W) (u : Within x ρ (num p) i)
    (c : Within y ρ .nil j) (a : Within z ρ (integer D) k) (b : Within v ρ (residue p α) l) :
    ∃ out : Option (ZMod p),
      Within ((((code.app x).app y).app z).app v) ρ (Search.opt out) (i+j+k+l+fee W) := by
  obtain ⟨out,w⟩ := go hp hd α ρ
  exact ⟨out,(Within.app (.app (.app (.app .lam u .lam) c .lam) a .lam) b w).mono
    (by unfold fee at *; omega)⟩

end Base
end BitYLocal
#print axioms BitYLocal.Base.run
