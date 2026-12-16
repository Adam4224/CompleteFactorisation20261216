module

public import BitYLocalOption
public import BitYLocalBase

@[expose] public section

/-! The search is run once, before the root-count selection.
A successful nonresidue triggers base-root verification, and a
successful verification constructs the two-sign table. -/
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
namespace UnitRoot
variable [Fact p.Prime] {h : ℕ} {α : ZMod p}
noncomputable def choose :=
  ((((((Signed.code.app (index 12)).app T.nil.literal).app T.nil.literal).app
    (index 9)).app T.nil.literal).app (index 0)).app (index 7)
noncomputable def base :=
  (((Base.code.app (index 11)).app T.nil.literal).app (index 8)).app (index 1)
noncomputable def found := (pairCode.app ((mapCode.app choose.lam).app base)).app (index 0)

def foundCost (W : ℕ) := Base.fee W+Signed.fee W+600

theorem found_run (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W)
    (p11 : Spot ρ 11 (num p)) (p8 : Spot ρ 8 (integer D))
    (p6 : Spot ρ 6 (num n)) (p1 : Spot ρ 1 (residue p α)) (p0 : Spot ρ 0 x) :
    ∃ t, Within found ρ (.pair t x) (foundCost W) ∧ Thin (p^(n+1)) (Signed.query W) t := by
  obtain ⟨v,ev⟩ := Base.run hp hd p11.atIndex Within.literal p8.atIndex p1.atIndex
  cases v with
  | none =>
    exact ⟨.nil,(pair (map_none choose ev) p0.atIndex).mono (by unfold foundCost; omega),
      Or.inl rfl⟩
  | some a =>
    let e := push (residue p a) choose ρ
    have u := idx 12 (num p) (env:=e) p11.next
    have d := idx 9 (integer D) (env:=e) p8.next
    have k := idx 7 (num n) (env:=e) p6.next
    have w := idx 0 (residue p a) (env:=e) rfl
    obtain ⟨s,z,l⟩ := Signed.run hp hn hpw hd u Within.literal Within.literal d Within.literal w k
    exact ⟨_,(pair (map_some ev z) p0.atIndex).mono (by unfold foundCost; omega),
      Or.inr ⟨s,rfl,l⟩⟩

noncomputable def ask :=
  ((((Search.code.app (index 9)).app T.nil.literal).app (index 3)).app (index 2)).app (index 1)
noncomputable def active :=
  (((((((((T.outer.fst.app T.arg.fst).app T.arg.snd).lam.lam.app
    (((index 2).app (index 1)).app (index 0)).lam.lam).app (index 1)).lam.lam.app (index 2)).app
    ((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app
      (index 1)).app ((index 3).app (index 0))).app (((index 3).app (index 0)).app (index 1)).lam).lam.lam
      ).lam.lam.lam.app ask).app ((pairCode.app T.nil.literal).app (index 0)).lam).app found.lam.lam)

def activeCost (W b h : ℕ) := foundCost W+Search.fee W b h+800

theorem active_run (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W)
    (p9 : Spot ρ 9 (num p)) (p6 : Spot ρ 6 (integer D))
    (p4 : Spot ρ 4 (num n)) (p3 : Spot ρ 3 (num b))
    (p2 : Spot ρ 2 (num h)) (p1 : Spot ρ 1 (.bits bits)) :
    ∃ t y, Within active ρ (.pair t y) (activeCost W b h) ∧
      Thin (p^(n+1)) (Signed.query W) t := by
  have k := Search.run hp b h bits p9.atIndex Within.literal p3.atIndex p2.atIndex p1.atIndex
  cases l : KalaiTonelliSearch.search p b h bits with
  | mk o w =>
    rw [l] at k
    cases o with
    | none =>
      have z := within_eval% active at ρ using [k]
      exact ⟨.nil,.bits w,z.mono (by unfold activeCost; omega),Or.inl rfl⟩
    | some a =>
      let e := put [residue p a,.bits w] found.lam.lam ρ
      obtain ⟨t,ev,hv⟩ := found_run (ρ:=e) (α:=a) (x:=.bits w) hp hn hpw hd p9 p6 p4 rfl rfl
      have z := within_eval% active at ρ using [k,ev]
      exact ⟨t,.bits w,z.mono (by unfold activeCost; omega),hv⟩

end UnitRoot
end BitYLocal
#print axioms BitYLocal.UnitRoot.active_run
