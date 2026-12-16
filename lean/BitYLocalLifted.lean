module

public import BitYLocalLift

@[expose] public section

/-! The seven-argument wrapper for the lifted root, including
value projection, exponent reconstruction and final residue cast. -/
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
namespace Hensel
open KalaiHenselRoot (digit step lift)
open BitYArithmetic (size_add size_mul)
variable [Fact p.Prime] {r : ℕ}
noncomputable def liftedCode := YPrograms.code.KalaiHenselRoot.liftedRoot
noncomputable def liftedBody := (T.right^[7]) liftedCode
noncomputable def reduce := liftedBody.right.left.right

theorem liftedShape : liftedCode = curry 7 liftedBody := rfl

def liftedFee (W : ℕ) := fee W+4*unitCost W+600

theorem liftedFee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => liftedFee (w N x)) :=
  ((fee_rate h).add ((Rate.c 4).left (unit_rate h))).add (Rate.c 600)

theorem reduce_run (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) (hr : r < p)
    (p7 : Spot ρ 7 (num p)) (p4 : Spot ρ 4 (integer D))
    (p1 : Spot ρ 1 (num n)) (p0 : Spot ρ 0 (integer r)) :
    ∃ a : ZMod (p^(n+1)), Within reduce ρ (residue _ a) (fee W+3*unitCost W+200) := by
  have n' : (n+1).size ≤ window W := (size_self _).trans (by unfold window; omega)
  have s := nAdd (small hn) (oneSmall W) p1.atIndex Within.literal
  have q := nPow (relax hpw) n' p7.atIndex s
  obtain ⟨t,ht,j⟩ := run hp hn hpw hd hr p7.atIndex p1.atIndex p4.atIndex p0.atIndex
  have k := zCast (D:=(t:ℤ)) (relax hpw) (relax ((Nat.size_le_size ht.le).trans hpw)) q j
  exact ⟨_,(Within.app (.app .lam k .lam) .literal Within.outer.left).mono (by omega)⟩

theorem lifted (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) {α : ZMod p} {A B C E F G H ρ : T} {i j k l s q t : ℕ}
    (a : Within A ρ (num p) i) (b : Within B ρ .nil j) (c : Within C ρ .nil k)
    (d : Within E ρ (integer D) l) (e : Within F ρ .nil s)
    (f : Within G ρ (residue p α) q) (g : Within H ρ (num n) t) :
    ∃ y : ZMod (p^(n+1)),
      Within (((((((liftedCode.app A).app B).app C).app E).app F).app G).app H) ρ (residue _ y)
        (i+j+k+l+s+q+t+liftedFee W) := by
  let env := put [num p,.nil,.nil,integer D,.nil,residue p α,num n] liftedCode ρ
  let v := push (integer α.val) reduce env
  have p6 := idx 6 (num p) (env:=env) rfl
  have p1 := idx 1 (residue p α) (env:=env) rfl
  have rw := castWrap (value (Fact.out : p.Prime).pos p6 (Within.app .lam p1 Within.arg))
  obtain ⟨y,h⟩ := reduce_run (ρ:=v) hp hn hpw hd α.val_lt rfl rfl rfl rfl
  have z := Within.app .lam rw h
  exact ⟨y,(Within.app (.app (.app (.app (.app (.app (.app .lam a .lam) b .lam) c .lam)
    d .lam) e .lam) f .lam) g z).mono (by unfold liftedFee; omega)⟩

end Hensel
end BitYLocal
#print axioms BitYLocal.Hensel.lifted
