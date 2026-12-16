module

public import BitYLocalUnitRoot

@[expose] public section

/-! The Euler gate either builds the empty table or enters the
search. Hensel processing is charged at preparation, then each
subsequent lookup is bounded by Signed.query. -/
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

theorem choose_yes (no : T) (u : Within x ρ (.bit true) i)
    (v : Within y (push .nil y ρ) z j) :
    Within (((dchooseCode.app x).app y.lam).app no.lam) ρ z (i+j+30) :=
  (BitYPre.choose_apply u .lam .lam (Call.body v)).mono (by omega)

theorem choose_no (yes : T) (u : Within x ρ (.bit false) i)
    (v : Within y (push .nil y ρ) z j) :
    Within (((dchooseCode.app x).app yes.lam).app y.lam) ρ z (i+j+30) :=
  (BitYPre.choose_apply u .lam .lam (Call.body v)).mono (by omega)

namespace UnitRoot
variable [Fact p.Prime] {h : ℕ}

noncomputable def code := YPrograms.code.KalaiLocalRootProgram.prepareUnit
noncomputable def inactive :=
  (pairCode.app ((T.arg.mk T.nil.literal).lam.app (((noneCode.app (index 6)).app
    ((powCode.app (index 9)).app ((addCode.app (index 4)).app (num 1).literal))).app
    T.nil.literal))).app (index 1)
noncomputable def gate := Euler.first 8 ((zmodIntCastCode.app (index 8)).app (index 5))
noncomputable def body := ((dchooseCode.app gate).app active.lam).app inactive.lam
theorem shape : code = curry 9 body := rfl

def fee (W b h : ℕ) := activeCost W b h+Euler.fee W+4*unitCost W+800
theorem fee_rate {X : ℕ → Type} {w b h : Cost X} (hw : Rate 0 w)
    (hb : Rate 0 b) (hh : Rate 0 h) : Rate 0 (fun N x => fee (w N x) (b N x) (h N x)) := by
  have c := Rate.c (X:=X)
  have s := ((Base.fee_rate hw).add (Signed.fee_rate hw)).add (c 600)
  have a := (s.add (Search.fee_rate hw hb hh)).add (c 800)
  exact ((a.add (Euler.fee_rate hw)).add ((c 4).left (unit_rate hw))).add (c 800)

omit [Fact p.Prime] in
theorem inactive_run (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (p9 : Spot ρ 9 (num p)) (p6 : Spot ρ 6 (integer D))
    (p4 : Spot ρ 4 (num n)) (p1 : Spot ρ 1 (.bits bits)) :
    ∃ t, Within inactive ρ (.pair t (.bits bits)) (2*unitCost W+300) ∧
      Thin (p^(n+1)) (Signed.query W) t := by
  have n' : (n+1).size ≤ window W := (size_self _).trans (by unfold window; omega)
  have s := nAdd (small hn) (oneSmall W) p4.atIndex Within.literal
  have q := nPow (relax hpw) n' p9.atIndex s
  obtain ⟨t,u,l⟩ := noRoots (q:=p^(n+1)) (K:=Signed.query W) p6.atIndex q
    (Within.literal (y:=.nil))
  exact ⟨_,(pair (somePair u) p1.atIndex).mono (by omega),Or.inr ⟨t,rfl,l⟩⟩

theorem go (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W)
    (p8 : Spot ρ 8 (num p)) (p5 : Spot ρ 5 (integer D))
    (p3 : Spot ρ 3 (num n)) (p2 : Spot ρ 2 (num b))
    (p1 : Spot ρ 1 (num h)) (p0 : Spot ρ 0 (.bits bits)) :
    ∃ t y, Within body ρ (.pair t y) (fee W b h-80) ∧
      Thin (p^(n+1)) (Signed.query W) t := by
  have cast := zCast (relax hp) (relax hd) p8.atIndex p5.atIndex
  have test := Euler.test hp (by decide : 8≤40) p8 cast
  by_cases eq : KalaiTonelli.fastPow (D:ZMod p) (p/2) = 1
  · rw [decide_eq_true eq] at test
    obtain ⟨t,y,q,hy⟩ := active_run (ρ:=push .nil active ρ) hp hn hpw hd p8.next p5.next p3.next
      p2.next p1.next p0.next
    exact ⟨t,y,(choose_yes inactive test q).mono (by unfold fee; omega),hy⟩
  · rw [decide_eq_false eq] at test
    obtain ⟨t,q,hy⟩ := inactive_run (ρ:=push .nil inactive ρ) hn hpw p8.next p5.next p3.next p0.next
    exact ⟨t,_,(choose_no active test q).mono (by unfold fee; omega),hy⟩

theorem run (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W)
    {A B C E F G H I J ρ : T} {i j k l s q t m r : ℕ}
    (a : Within A ρ (num p) i) (b' : Within B ρ .nil j) (c : Within C ρ .nil k)
    (d : Within E ρ (integer D) l) (e : Within F ρ .nil s)
    (f : Within G ρ (num n) q) (g : Within H ρ (num b) t)
    (u : Within I ρ (num h) m) (v : Within J ρ (.bits bits) r) :
    ∃ x y, Within (((((((((code.app A).app B).app C).app E).app F).app G).app H).app I).app J)
      ρ (.pair x y) (i+j+k+l+s+q+t+m+r+fee W b h) ∧ Thin (p^(n+1)) (Signed.query W) x := by
  let env := put [num p,.nil,.nil,integer D,.nil,num n,num b,num h,.bits bits] code ρ
  obtain ⟨x,y,w,l⟩ := go (b:=b) (h:=h) (bits:=bits) (ρ:=env) hp hn hpw hd rfl rfl rfl rfl rfl rfl
  exact ⟨x,y,(Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam a .lam) b' .lam)
    c .lam) d .lam) e .lam) f .lam) g .lam) u .lam) v w).mono (by unfold fee at *; omega),l⟩

end UnitRoot
end BitYLocal
#print axioms BitYLocal.UnitRoot.run
