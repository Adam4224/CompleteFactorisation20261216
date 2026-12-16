module

public import BitYLocalLifted

@[expose] public section

/-! Price the signed local root and the Fin 2 conversion in the
selector. A call returns an actual residue at the requested modulus. -/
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
def Signing (q K : ℕ) (x : T) : Prop :=
  ∀ b : Bool, ∃ y : ZMod q, Call x (.bit b) (residue q y) K

def Narrow (q K : ℕ) (x : T) : Prop :=
  ∃ s : ℕ, x.left = num s ∧ s ≤ 2 ∧
    ∀ i < s, ∃ y : ZMod q, Call x.right.left (num i) (residue q y) K

def Thin (q K : ℕ) (x : T) : Prop :=
  x = .nil ∨ ∃ t, x = .pair t .nil ∧ Narrow q K t

namespace Signed
noncomputable def sign := YPrograms.code.KalaiHenselRoot.signRoot
noncomputable def signBody := (T.right^[4]) sign
noncomputable def localRoot := YPrograms.code.KalaiHenselRoot.localRoot

theorem sign_eq : sign = curry 4 signBody := rfl

theorem signs (pos : 0<q) (h : q.size ≤ W) (D : ℤ) (a : ZMod q) (ρ : T) :
    Signing q (3*unitCost W+500) (.pair signBody (put [integer D,num q,residue q a] sign ρ)) := by
  let e := put [integer D,num q,residue q a] sign ρ
  intro b
  let neg := (T.outer.fst.lam.lam.app ((getNeg (index 3)).app (T.arg.lam.app (index 2)))).app
    T.nil.literal
  have h (b : Bool) (u : T) :
      Within neg (push u neg (push (.bit b) signBody e)) (residue q (-a)) (3*unitCost W+150) := by
    let env := push u neg (push (.bit b) signBody e)
    have p := idx 3 (num q) (env:=env) rfl
    have v := idx 2 (residue q a) (env:=env) rfl
    have n := negative pos (relax h) p (Within.app .lam v Within.arg)
    exact (Within.app (.app .lam n .lam) .literal Within.outer.left).mono (by omega)
  cases b with
  | false =>
    have z := within_eval% signBody at (push (.bit false) signBody e) using [h false]
    exact ⟨a,Call.body (z.mono (by omega))⟩
  | true =>
    have z := within_eval% signBody at (push (.bit true) signBody e) using [h true]
    exact ⟨-a,Call.body (z.mono (by omega))⟩

variable [Fact p.Prime]

def start (W : ℕ) := Hensel.liftedFee W+2*unitCost W+400

theorem localCall (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) {α : ZMod p} {A B C E F G H ρ : T} {i j k l s q t : ℕ}
    (a : Within A ρ (num p) i) (b : Within B ρ .nil j) (c : Within C ρ .nil k)
    (d : Within E ρ (integer D) l) (e : Within F ρ .nil s)
    (f : Within G ρ (residue p α) q) (g : Within H ρ (num n) t) :
    ∃ y, Within (((((((localRoot.app A).app B).app C).app E).app F).app G).app H) ρ y
      (i+j+k+l+s+q+t+start W) ∧ Signing (p^(n+1)) (3*unitCost W+500) y := by
  let env := put [num p,.nil,.nil,integer D,.nil,residue p α,num n] localRoot ρ
  have p6 := idx 6 (num p) (env:=env) rfl
  have p3 := idx 3 (integer D) (env:=env) rfl
  have p1 := idx 1 (residue p α) (env:=env) rfl
  have p0 := idx 0 (num n) (env:=env) rfl
  have n' : (n+1).size ≤ window W := (size_self _).trans (by unfold window; omega)
  have s' := nAdd (small hn) (oneSmall W) p0 Within.literal
  have pw := nPow (relax hpw) n' p6 s'
  obtain ⟨r,lifted⟩ := Hensel.lifted hp hn hpw hd p6 Within.literal Within.literal p3
    Within.literal p1 p0
  have pos := modulus_pos (Fact.out : p.Prime) (n+1)
  refine ⟨_,?_,signs pos hpw D r env⟩
  have w : Within (((sign.app (index 3)).app _).app _) env _ _ :=
    Within.app (.app (.app .lam p3 .lam) pw .lam) lifted Within.lam
  exact (Within.app (.app (.app (.app (.app (.app (.app .lam a .lam) b .lam) c .lam)
    d .lam) e .lam) f .lam) g w).mono (by unfold start; omega)

end Signed
end BitYLocal
#print axioms BitYLocal.Signed.localCall
