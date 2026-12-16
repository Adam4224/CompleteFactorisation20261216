module

public import BitYLocalEven
public import BitYLocalGrid

@[expose] public section

/-! A ramified lift uses the existing selector once on the
remainder of the index, followed by one evenLift on the quotient
and the selected residue. The size-zero case has no legal query. -/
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
variable {x y z a v s g u f r ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Ramify
open BitYArithmetic (size_add size_mul)
variable [Fact p.Prime] {t : ℕ} {D' : ℤ} {α : ZMod (p^m)}
noncomputable def pick :=
  (pairCode.app (T.arg.fst.lam.app (index 0))).app
    (((index 0).snd.fst.lam.app (index 3)).app (T.arg.snd.lam.app (index 0)))
noncomputable def cut :=
  pick.lam.app (((index 0).fst.lam.app (index 1)).app (index 0))

noncomputable def make :=
  ((((((((code.app (index 10)).app (index 9)).app (index 8)).app T.nil.literal).app
    (index 6)).app (index 5)).app T.nil.literal).app (T.arg.fst.lam.app (index 0))).app
      (T.arg.snd.lam.app (index 0))

noncomputable def table :=
  ((mulCode.app ((powCode.app (index 9)).app (index 7))).app ((index 0).fst.lam.app (index 2))).mk
    (((compose.app make.lam).app (index 0)).mk (T.nil.literal.mk T.nil.literal))

noncomputable def grid :=
  Grid.code ((powCode.app (index 7)).app (index 5)) ((index 0).fst.lam.app (index 0))
noncomputable def liftBody := (table.lam.app cut.lam).lam.app grid
noncomputable def liftCode := YPrograms.code.KalaiLocalRootProgram.liftCode
theorem shape_lift : liftCode = curry 8 liftBody := rfl

def subquery (W K : ℕ) := 2*unitCost W+K+400
def query (W K : ℕ) := subquery W K+bound W+280
def fee (W : ℕ) := 4*unitCost W+500

theorem query_rate {X : ℕ → Type} {w k : Cost X} (hw : Rate 0 w) (hk : Rate 0 k) :
    Rate 0 (fun N x => query (w N x) (k N x)) :=
  (((((Rate.c 2).left (unit_rate hw)).add hk).add (Rate.c 400)).add
    (bound_rate hw)).add (Rate.c 280)

theorem fee_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) :=
  ((Rate.c 4).left (unit_rate hw)).add (Rate.c 500)

theorem pick_run {α : ZMod q} (p3 : Spot ρ 3 x) (p0 : Spot ρ 0 (.pair (num i) (num j)))
    (h : Call x.right.left (num j) (residue _ α) K) :
    Within pick ρ (.pair (num i) (residue _ α)) (K+80) := by
  have m := Within.app .lam p0.atIndex Within.arg.left
  have d := Within.app .lam p0.atIndex Within.arg.right
  have y := Within.app .lam p3.atIndex Within.arg.snd.fst
  exact (pair m (h.run y d)).mono (by omega)

theorem split_run (p1 : Spot ρ 1 x) (p0 : Spot ρ 0 y)
    (hg : Grid W n b y) (hx : ∀ j < b, ∃ a : ZMod q, Call x.right.left (num j) (residue q a) K)
    (hi : i < n*b) :
    ∃ j < n, ∃ a : ZMod q, Call (.pair cut ρ) (num i) (.pair (num j) (residue q a))
      (subquery W K) := by
  have pos : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hi)
  have hj : i / b < n := (Nat.div_lt_iff_lt_mul pos).mpr hi
  obtain ⟨a,h⟩ := hx (i%b) (Nat.mod_lt _ pos)
  let e := push (num i) cut ρ
  let u := push (T.pair (num (i/b)) (num (i%b))) pick e
  have sel := Within.app .lam (idx 1 y (env:=e) p0.next) Within.arg.fst
  have v := (hg i hi).run sel (idx 0 (num i) (env:=e) rfl)
  have z := pick_run (ρ:=u) (i:=i/b) p1.next.next rfl h
  exact ⟨i/b,hj,a,Call.body ((Within.app .lam v z).mono (by unfold subquery; omega))⟩

theorem make_call (h : m+2*t ≤ W) (hpw : (p^(m+2*t)).size ≤ W) (hi : i < p^t)
    (p9 : Spot ρ 9 (num p)) (p8 : Spot ρ 8 (num m)) (p7 : Spot ρ 7 (num t))
    (p5 : Spot ρ 5 x) (p4 : Spot ρ 4 y) (a : ZMod (p^m)) :
    ∃ z, Call (.pair make ρ) (.pair (num i) (residue _ a)) z (bound W+200) := by
  let e := push (T.pair (num i) (residue _ a)) make ρ
  have u := idx 0 (T.pair (num i) (residue _ a)) (env:=e) rfl
  obtain ⟨z,w⟩ := run h hpw hi (idx 10 (num p) (env:=e) p9.next) p8.next.atIndex p7.next.atIndex
    (Within.literal (y:=.nil)) p5.next.atIndex p4.next.atIndex (Within.literal (y:=.nil))
    (Within.app .lam u Within.arg.left) (Within.app .lam u Within.arg.right)
  exact ⟨z,Call.body (w.mono (by omega))⟩

theorem build (h : m+2*t ≤ W) (hpw : (p^(m+2*t)).size ≤ W)
    (p7 : Spot ρ 7 (num p)) (p6 : Spot ρ 6 (num m)) (p5 : Spot ρ 5 (num t))
    (p3 : Spot ρ 3 z) (p2 : Spot ρ 2 v) (p0 : Spot ρ 0 x)
    (hc : Narrow (p^m) K x) :
    ∃ a, Within liftBody ρ a (fee W-80) ∧ Select (query W K) a := by
  obtain ⟨s,hs,h2,hc⟩ := hc
  have hp := (Fact.out : p.Prime)
  have ht := subpower hp hpw (show t ≤ m+2*t by omega)
  have st := small (show t ≤ W by omega)
  have sw : s.size ≤ window W := (size_self s).trans (by unfold window; omega)
  have a := nPow (relax ht) st p7.atIndex p5.atIndex
  have fst : Within ((index 0).fst.lam.app (index 0)) ρ (num s) 12 := by
    rw [← hs]
    exact (Within.app .lam p0.atIndex Within.arg.fst).mono (by omega)
  obtain ⟨g,hg,pg⟩ := Grid.run ht h2 a fst
  let u := push g (table.lam.app cut.lam) ρ
  let e := push (T.pair cut u) table u
  have r := nPow (relax ht) st (idx 9 (num p) (env:=e) p7.next.next) p5.next.next.atIndex
  have size : Within ((index 0).fst.lam.app (index 2)) e (num s) 18 := by
    rw [← hs]
    exact (Within.app .lam (idx 2 x (env:=e) p0.next.next) Within.arg.fst).mono (by omega)
  have l := nMul (relax ht) sw r size
  have c := comp_make (Within.lam (p:=make)) (idx 0 (T.pair cut u) (env:=e) rfl)
  have a' := Within.mk l (Within.mk c (Within.mk (Within.literal (y:=.nil)) (Within.literal (y:=.nil))))
  refine ⟨_,(Within.app .lam hg (.app .lam .lam a')).mono (by unfold fee; omega),
    p^t*s,rfl,?_⟩
  intro i hi
  obtain ⟨j,hj,α,k⟩ := split_run (ρ:=u) p0.next rfl pg hc hi
  obtain ⟨out,w⟩ := make_call (ρ:=e) h hpw hj p7.next.next p6.next.next p5.next.next
    p3.next.next p2.next.next α
  exact ⟨out,(comp_call k w e).mono (by unfold query; omega)⟩

theorem run_lift (h : m+2*t ≤ W) (hpw : (p^(m+2*t)).size ≤ W)
    {A B C E F G H I ρ : T} {x y z a v : T} {j k l s q r n e : ℕ}
    (u1 : Within A ρ (num p) j) (u2 : Within B ρ (num m) k) (u3 : Within C ρ (num t) l)
    (u4 : Within E ρ x s) (u5 : Within F ρ y q) (u6 : Within G ρ z r)
    (u7 : Within H ρ a n) (u8 : Within I ρ v e) (hc : Narrow (p^m) K v) :
    ∃ f, Within ((((((((liftCode.app A).app B).app C).app E).app F).app G).app H).app I)
      ρ f (j+k+l+s+q+r+n+e+fee W) ∧ Select (query W K) f := by
  let env := put [num p,num m,num t,x,y,z,a,v] liftCode ρ
  obtain ⟨f,hf,s⟩ := build (ρ:=env) (z:=y) (v:=z) h hpw rfl rfl rfl rfl rfl rfl hc
  exact ⟨f,(Within.app (.app (.app (.app (.app (.app (.app (.app .lam u1 .lam) u2 .lam)
    u3 .lam) u4 .lam) u5 .lam) u6 .lam) u7 .lam) u8 hf).mono (by unfold fee at *; omega),s⟩

end Ramify
end BitYLocal
#print axioms BitYLocal.Ramify.run_lift
