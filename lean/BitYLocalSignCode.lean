module

public import BitYLocalSign

@[expose] public section

/-! Preparation of a two-sign code pays the full lift at construction.
Only the choice of sign is delayed until the eventual selector call. -/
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

def composeBody := (index 2).app ((index 1).app (index 0))
def compose := curry 3 composeBody
def composed (f g ρ : T) := T.pair composeBody (put [f,g] compose ρ)

theorem comp_make (h : Within x ρ f i) (t : Within y ρ g j) :
    Within ((compose.app x).app y) ρ (composed f g ρ) (i+j+6) :=
  (Within.app (.app .lam h .lam) t .lam).mono (by omega)

theorem comp_call (h : Call g x y i) (t : Call f y z j) (ρ : T) :
    Call (composed f g ρ) x z (i+j+20) := by
  let e := put [f,g,x] compose ρ
  have u := h.run (idx 1 g (env:=e) rfl) (idx 0 x (env:=e) rfl)
  exact Call.body ((t.run (idx 2 f (env:=e) rfl) u).mono (by omega))

namespace Signed
def ofOne :=
  (((ternaryZ fun n _ a => (modCode.app a).app n).app (num 2).literal).app T.nil.literal).app
    (num 1).literal
def test := (eqCode.app (T.arg.lam.app (index 0))).app (T.arg.lam.app ofOne)

theorem ofOne_run (ρ : T) : Within ofOne ρ (num 1) 500 := by
  let z := (modCode.app T.arg).app T.outer.snd.snd.fst
  let e := put [num 2,.nil,num 1] (curry 3 z) ρ
  have q := BitYPre.mod_apply (idx 0 (num 1) (env:=e) rfl) (idx 2 (num 2) (env:=e) rfl)
  exact (Within.app (.app (.app .lam .literal .lam) .literal .lam) .literal q).mono (by decide)

theorem test_run (ρ : T) (i : ℕ) :
    Call (.pair test ρ) (num i) (.bit (decide (i=1))) 800 := by
  let e := push (num i) test ρ
  have z := Within.app .lam (idx 0 (num i) (env:=e) rfl) Within.arg
  have h := BitYPre.eq_apply z (Within.app .lam (ofOne_run e) Within.arg)
  have l := min_le_right i.size (Nat.size 1)
  rw [show Nat.size 1=1 from rfl] at l h
  exact Call.body (h.mono (by omega))

theorem conversion (ρ : T) :
    Within ((index 0).fst.lam.app YPrograms.code.finTwoEquiv) ρ (.pair test ρ) 40 := by
  have u := within_eval% ((index 0).fst.lam.app YPrograms.code.finTwoEquiv) at ρ using []
  exact u.mono (by omega)

def fee (W : ℕ) := start W+400
def query (W : ℕ) := 3*unitCost W+1500

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) :=
  (((Hensel.liftedFee_rate h).add ((Rate.c 2).left (unit_rate h))).add (Rate.c 400)).add (Rate.c 400)

theorem query_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => query (w N x)) :=
  ((Rate.c 3).left (unit_rate h)).add (Rate.c 1500)

noncomputable def code := YPrograms.code.KalaiLocalRootProgram.signCode

variable [Fact p.Prime]
theorem run (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) {α : ZMod p} {A B C E F G H ρ : T} {i j k l s q t : ℕ}
    (a : Within A ρ (num p) i) (b : Within B ρ .nil j) (c : Within C ρ .nil k)
    (d : Within E ρ (integer D) l) (e : Within F ρ .nil s)
    (f : Within G ρ (residue p α) q) (g : Within H ρ (num n) t) :
    ∃ y, Within (((((((code.app A).app B).app C).app E).app F).app G).app H) ρ y
      (i+j+k+l+s+q+t+fee W) ∧ Narrow (p^(n+1)) (query W) y := by
  let env := put [num p,.nil,.nil,integer D,.nil,residue p α,num n] code ρ
  have p6 := idx 6 (num p) (env:=env) rfl
  have p3 := idx 3 (integer D) (env:=env) rfl
  have p1 := idx 1 (residue p α) (env:=env) rfl
  have p0 := idx 0 (num n) (env:=env) rfl
  obtain ⟨v,h,hv⟩ := localCall hp hn hpw hd p6 Within.literal Within.literal p3
    Within.literal p1 p0
  have q := comp_make h (conversion env)
  have z := Within.mk (Within.literal (y:=num 2)) (Within.mk q (Within.mk
    (Within.literal (y:=.nil)) (Within.literal (y:=.nil))))
  refine ⟨_,(Within.app (.app (.app (.app (.app (.app (.app .lam a .lam) b .lam) c .lam)
    d .lam) e .lam) f .lam) g z).mono (by unfold fee; omega),2,rfl,le_rfl,?_⟩
  intro i _
  obtain ⟨y,call⟩ := hv (decide (i=1))
  exact ⟨y,(comp_call (test_run env i) call env).mono (by unfold query; omega)⟩

end Signed
end BitYLocal
#print axioms BitYLocal.Signed.run
