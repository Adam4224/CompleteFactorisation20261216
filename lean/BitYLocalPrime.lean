module

public import BitYLocalPrimeEven

@[expose] public section

/-! Each odd-prime input follows one of three paths after scanning
the p-valuation, with the requested exponent as the scan limit. -/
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
namespace OddPrime
open KalaiRamifiedRoots (strip strip_spec)
variable [Fact p.Prime] {h c : ℕ} {D' : ℤ}

omit [Fact p.Prime] in
theorem odd_run (he : e ≤ W) (hc : c < e) (hpw : (p^e).size ≤ W)
    (D D' : ℤ) (b k : ℕ) (bits : List Bool) (ρ : T) :
    ∃ x y, Within odd (push .nil odd (ctx D p e b k c D' bits ρ)) (.pair x y)
      (oddCost W) ∧ Built (query W) x := by
  let v := push .nil odd (ctx D p e b k c D' bits ρ)
  let t := c/2
  let n := e-2*t
  have p8 := idx 8 (num e) (env:=v) rfl
  have p1 := idx 1 (num t) (env:=v) rfl
  have ht : 2*t ≤ e := by unfold t; omega
  have ht' : t ≤ W := by omega
  have s := nMul (twoSmall W) (small ht') Within.literal p1
  have d := nSub (small he) (small (ht.trans he)) p8 s
  let u := push (num n) oddRoots v
  have p12 := idx 12 (num p) (env:=u) rfl
  have p10 := idx 10 (integer D) (env:=u) rfl
  have p2 := idx 2 (num t) (env:=u) rfl
  have p0 := idx 0 (num n) (env:=u) rfl
  have eq : n+2*t=e := Nat.sub_add_cancel ht
  have hw : (p^(n+2*t)).size ≤ W := by rw [eq]; exact hpw
  have add := Ramify.double (eq.le.trans he) p0 p2
  have q := nPow (relax hw) (small (eq.le.trans he)) p12 add
  obtain ⟨a,h,ha⟩ := noRoots (q:=p^e) (K:=query W) p10 q (Within.literal (y:=.nil))
  let w := push a empty u
  have z := pair (somePair (idx 0 a (env:=w) rfl)) (idx 7 (.bits bits) (env:=w) rfl)
  obtain ⟨r,zr,_,g⟩ := ha
  have sel : Select (query W) a := by
    refine ⟨r,zr,fun i hi => ?_⟩
    obtain ⟨y,h⟩ := g i hi
    exact ⟨_,h⟩
  exact ⟨_,_,(Within.app .lam d (.app .lam h z)).mono (by unfold oddCost; omega),Or.inr ⟨a,rfl,sel⟩⟩

theorem mixed_run (hp : p.size ≤ W) (he : e ≤ W) (hc : c < e)
    (hpw : (p^e).size ≤ W) (hd' : D'.natAbs.size ≤ W)
    (D : ℤ) (b k : ℕ) (bits : List Bool) (ρ : T) :
    ∃ x y, Within mixed (push .nil mixed (base D p e b k c D' bits ρ)) (.pair x y)
      (parityCost W b k) ∧ Built (query W) x := by
  let v := push .nil mixed (base D p e b k c D' bits ρ)
  let u := ctx D p e b k c D' bits ρ
  have p1 := idx 1 (T.pair (num c) (integer D')) (env:=v) rfl
  have p2 := idx 2 (T.pair (num c) (integer D')) (env:=u) rfl
  have ch := small (hc.le.trans he)
  have d := nDiv ch (Within.app .lam p1 Within.arg.left) (Within.literal (y:=num 2))
  have m := nMod ch (Within.app .lam p2 Within.arg.left) (Within.literal (y:=num 2))
  have eq := eq_test (small (show c%2 ≤ W by have := Nat.mod_le c 2; omega))
    m (Within.literal (y:=num 1))
  by_cases h : c%2=1
  · rw [decide_eq_true h] at eq
    obtain ⟨x,y,w,l⟩ := odd_run he hc hpw D D' b k bits ρ
    exact ⟨x,y,(Within.app .lam d (choose_yes even eq w)).mono (by unfold parityCost; omega),l⟩
  · rw [decide_eq_false h] at eq
    obtain ⟨x,y,w,l⟩ := even_run hp he hc h hpw hd' D b k bits ρ
    exact ⟨x,y,(Within.app .lam d (choose_no odd eq w)).mono (by unfold parityCost; omega),l⟩

theorem test_run (hp : p.size ≤ W) (he : e ≤ W) (hc : c ≤ e)
    (hpw : (p^e).size ≤ W) (hd' : D'.natAbs.size ≤ W)
    (D : ℤ) (b k : ℕ) (bits : List Bool) (ρ : T) :
    ∃ x y, Within test (base D p e b k c D' bits ρ) (.pair x y)
      (parityCost W b k+ZeroTable.fee W+unitCost W+400) ∧ Built (query W) x := by
  let v := base D p e b k c D' bits ρ
  have p5 := idx 5 (num e) (env:=v) rfl
  have p0 := idx 0 (T.pair (num c) (integer D')) (env:=v) rfl
  have eq := eq_test (small (hc.trans he)) (Within.app .lam p0 Within.arg.left) p5
  by_cases h : c=e
  · rw [decide_eq_true h] at eq
    let u := push .nil full v
    have p9 := idx 9 (num p) (env:=u) rfl
    have p7 := idx 7 (integer D) (env:=u) rfl
    have p6 := idx 6 (num e) (env:=u) rfl
    have p3 := idx 3 (.bits bits) (env:=u) rfl
    obtain ⟨a,z,l⟩ := ZeroTable.run he hpw p9 p6 (Within.literal (y:=.nil)) p7 (Within.literal (y:=.nil))
    have w := pair (somePair z) p3
    exact ⟨_,_,(choose_yes mixed eq w).mono (by omega),Or.inr ⟨a,rfl,l.mono (by unfold query; omega)⟩⟩
  · rw [decide_eq_false h] at eq
    obtain ⟨x,y,w,l⟩ := mixed_run hp he (lt_of_le_of_ne hc h) hpw hd' D b k bits ρ
    exact ⟨x,y,(choose_no full eq w).mono (by omega),l⟩

theorem run (hp : p.size ≤ W) (he : e ≤ W) (hpw : (p^e).size ≤ W) (hd : D.natAbs.size ≤ W)
    (b k : ℕ) (bits : List Bool) (ρ : T) :
    ∃ x y, Within program (pre D p e b k bits ρ) (.pair x y)
      (fee W b k) ∧ Built (query W) x := by
  let v := pre D p e b k bits ρ
  have p7 := idx 7 (num p) (env:=v) rfl
  have p5 := idx 5 (integer D) (env:=v) rfl
  have p4 := idx 4 (num e) (env:=v) rfl
  have d := Strip.run (Fact.out : p.Prime).pos hp he hd p7 p4 p5
  have hc := (strip_spec p e D).1
  have hd' := (Strip.width p e D).trans hd
  obtain ⟨x,y,w,l⟩ := test_run hp he hc hpw hd' D b k bits ρ
  exact ⟨x,y,(Within.app .lam d w).mono (by unfold fee; omega),l⟩

end OddPrime
end BitYLocal
#print axioms BitYLocal.OddPrime.run
