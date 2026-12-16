module

public import BitYPreLogic
public import BitYLocalTonelliRun

@[expose] public section

/-! The two Euler checks, decomposition of p-1 and the three initial
powers for the installed Tonelli routine. All exponents sent to
binary powering are bounded in bit length by the width of p. -/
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
namespace PrimeRoot
open KalaiTonelli (splitTwos fastPow)
open BitYCarried (twosFee twos_bound twos_counted)

noncomputable def initial :=
  let exp := (divCode.app ((addCode.app (index 0)).app (num 1).literal)).app (num 2).literal
  let pow := Power.code 9
  let init := ((Tonelli.code.app (index 4)).app (index 1)).app (index 1)
  ((init.app ((pow.app (index 2)).app (index 0))).app ((pow.app (index 3)).app (index 0))).app
    ((pow.app (index 3)).app exp)

noncomputable def ready :=
  (((((curry 5 initial).app (zmodEqCode.app (index 4))).app (index 2)).app (index 1)).app
    (T.arg.fst.lam.app (index 0))).app (T.arg.snd.lam.app (index 0))
noncomputable def beginRoot :=
  ready.lam.app (YPrograms.code.KalaiTonelli.splitTwos.app ((subCode.app (index 3)).app (num 1).literal))
noncomputable def both :=
  ((((T.outer.fst.lam.lam.app ((YPrograms.code.Bool.and.app (T.arg.lam.app (index 1))).app
    (T.arg.lam.app (index 0)))).app T.nil.literal).lam.lam.app (Euler.first 3 (index 1))).app
    (Euler.second 3 (index 0)))
noncomputable def body := both.branch T.nil.literal beginRoot
noncomputable def code := YPrograms.code.KalaiTonelli.root
theorem code_eq : code = curry 4 body := rfl

def basic (W : ℕ) := Tonelli.fee W+3*Power.fee W+2*unitCost W+300
def bound (W : ℕ) := basic W+twosFee W+unitCost W+200
def fee (W : ℕ) := bound W+2*Euler.fee W+300

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) := by
  have c := Rate.c (X:=X)
  have x := ((Tonelli.fee_rate h).add ((c 3).left (Power.fee_rate h))).add ((c 2).left (unit_rate h))
  have y := ((x.add (c 300)).add (BitYCarried.twos_rate h)).add (unit_rate h)
  exact ((y.add (c 200)).add ((c 2).left (Euler.fee_rate h))).add (c 300)

variable [Fact p.Prime] {α β : ZMod p}

theorem initial_run (hp : p.size ≤ W) (ctx : Spot ρ 9 (num p))
    (eq : Spot ρ 4 (comparator p η)) (a : Spot ρ 3 (residue p α)) (b : Spot ρ 2 (residue p β))
    (s : Spot ρ 1 (num n)) (d : Spot ρ 0 (num q)) (hn : n ≤ W) (hq : q+1 ≤ p) :
    ∃ y : Option (ZMod p), Within initial ρ (Search.opt y) (basic W) := by
  have pos := (Fact.out : p.Prime).pos
  have sq := (Nat.size_le_size (show q≤p by omega)).trans hp
  have sq' := (Nat.size_le_size hq).trans hp
  have one := (Nat.size_le_size (show 1≤p by omega)).trans hp
  have add := nAdd (relax sq) (relax one) d.atIndex Within.literal
  have div := nDiv (relax sq') add (Within.literal (y:=num 2))
  have z := Power.run pos (relax hp) (by decide : 9 ≤ 40) ctx sq b.atIndex d.atIndex
  have t := Power.run pos (relax hp) (by decide : 9 ≤ 40) ctx sq a.atIndex d.atIndex
  have r := Power.run pos (relax hp) (by decide : 9 ≤ 40) ctx
    ((divisor_size _ _).trans sq') a.atIndex div
  exact ⟨_,(Tonelli.run hp ctx hn hn eq.atIndex s.atIndex s.atIndex z t r).mono
    (by unfold basic; omega)⟩

theorem prep (hp : p.size ≤ W) (ctx : Spot ρ 3 (num p))
    (a : Spot ρ 1 (residue p α)) (b : Spot ρ 0 (residue p β)) :
    ∃ y : Option (ZMod p), Within beginRoot ρ (Search.opt y) (bound W) := by
  have pos := (Fact.out : p.Prime).pos
  have one := (Nat.size_le_size (show 1≤p by omega)).trans hp
  let u := splitTwos (p-1)
  let e := push (.pair (num u.1) (num u.2)) ready ρ
  let f := put [comparator p e,residue p α,residue p β,num u.1,num u.2] (curry 5 initial) e
  have sq := (Nat.size_le_size (Nat.sub_le p 1)).trans hp
  obtain ⟨hs,hd⟩ := twos_bound (p-1)
  obtain ⟨y,h⟩ := initial_run (ρ:=f) (η:=e) (α:=α) (β:=β)
    hp ctx rfl rfl rfl rfl rfl (hs.trans sq) (q:=(splitTwos (p-1)).2) (by omega)
  have tv := twos_counted (nSub (relax hp) (relax one) ctx.atIndex Within.literal)
  have he : Within (zmodEqCode.app (index 4)) e (comparator p e) 20 :=
    (Within.app .lam (idx 4 (num p) (env:=e) ctx.next) .lam).mono (by decide)
  have sel := idx 0 (T.pair (num u.1) (num u.2)) (env:=e) rfl
  have hs' := Within.app .lam sel (Within.arg (f:=T.pair T.arg.fst e)).left
  have hd' := Within.app .lam sel (Within.arg (f:=T.pair T.arg.snd e)).right
  have z : Within ready e (Search.opt y) _ :=
    Within.app (.app (.app (.app (.app .lam he .lam) a.next.atIndex .lam)
      b.next.atIndex .lam) hs' .lam) hd' h
  have fee : twosFee (p-1).size ≤ twosFee W := by unfold twosFee; gcongr
  exact ⟨y,(Within.app .lam tv z).mono (by unfold bound; omega)⟩

theorem root (hp : p.size ≤ W) (ctx : Spot ρ 3 (num p))
    (a : Spot ρ 1 (residue p α)) (b : Spot ρ 0 (residue p β)) :
    ∃ y : Option (ZMod p), Within body ρ (Search.opt y) (fee W-40) := by
  have c := Euler.test hp (by decide : 3≤40) ctx a.atIndex
  have d := Euler.nonresidue hp (by decide : 3≤40) ctx b.atIndex
  have g := BitYPre.decision_and_apply c d
  cases eq : (decide (fastPow α (p/2)=1) && decide (fastPow β (p/2)= -1)) with
  | false =>
    rw [eq] at g
    exact ⟨none,(Within.no g .literal).mono (by unfold fee; omega)⟩
  | true =>
    rw [eq] at g
    obtain ⟨_,w⟩ := prep hp ctx a b
    exact ⟨_,(Within.yes g w).mono (by unfold fee; omega)⟩

theorem run (hp : p.size ≤ W) (u : Within x ρ (num p) i)
    (c : Within y ρ .nil j) (a : Within z ρ (residue p α) k) (b : Within v ρ (residue p β) l) :
    ∃ out : Option (ZMod p),
      Within ((((code.app x).app y).app z).app v) ρ (Search.opt out) (i+j+k+l+fee W) := by
  let e := put [num p,.nil,residue p α,residue p β] code ρ
  obtain ⟨out,w⟩ := root (ρ:=e) (α:=α) (β:=β) hp rfl rfl rfl
  exact ⟨out,(Within.app (.app (.app (.app .lam u .lam) c .lam) a .lam) b w).mono
    (by unfold fee at *; omega)⟩

end PrimeRoot
end BitYLocal
#print axioms BitYLocal.PrimeRoot.run
