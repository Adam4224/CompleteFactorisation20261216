module

public import BitYLocalPrimeShape

@[expose] public section

/-! Enter the unit table only for a strictly smaller even
valuation. Its modulus multiplied by the square of the free
factor is exactly the original prime power. -/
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

noncomputable def ctxEven (D : ℤ) (p e b h c : ℕ) (D' : ℤ) (bits : List Bool) (ρ : T) :=
  push (num (e-c-1)) unit (push .nil even (ctx D p e b h c D' bits ρ))

theorem reduce_exp (he : e ≤ W) (hc : c < e) (hv : c%2 ≠ 1)
    (hpw : (p^e).size ≤ W) (h : Narrow (p^(e-c-1+1)) (Signed.query W) x)
    (D D' : ℤ) (b k : ℕ) (bits : List Bool) (ρ y : T) :
    ∃ z, Within expand (push x expand (push (.pair (.pair x .nil) y) map
      (ctxEven D p e b k c D' bits ρ))) z (Ramify.fee W+unitCost W+220) ∧
      Select (query W) z := by
  let v := push x expand (push (.pair (.pair x .nil) y) map (ctxEven D p e b k c D' bits ρ))
  have p14 := idx 14 (num p) (env:=v) rfl
  have p12 := idx 12 (integer D) (env:=v) rfl
  have p6 := idx 6 (Strip.pack (c,D')) (env:=v) rfl
  have p4 := idx 4 (num (c/2)) (env:=v) rfl
  have p2 := idx 2 (num (e-c-1)) (env:=v) rfl
  have p0 := idx 0 x (env:=v) rfl
  have heq : e-c-1+1+2*(c/2) = e := by omega
  have q : (p^(e-c-1+1+2*(c/2))).size ≤ W := by rw [heq]; exact hpw
  have n := nAdd (small (by omega : e-c-1 ≤ W)) (oneSmall W) p2 Within.literal
  obtain ⟨z,w,l⟩ := Ramify.run_lift (heq.le.trans he) q p14 n p4 (Within.literal (y:=.nil))
    p12 (Within.app .lam p6 Within.arg.snd) (Within.literal (y:=.nil)) p0 h
  exact ⟨z,w.mono (by omega),l.mono (by unfold query; omega)⟩

theorem map_run (he : e ≤ W) (hc : c < e) (hv : c%2 ≠ 1)
    (hpw : (p^e).size ≤ W) (h : Thin (p^(e-c-1+1)) (Signed.query W) x)
    (D D' : ℤ) (b k : ℕ) (bits : List Bool) (ρ y : T) :
    ∃ z, Within map (push (.pair x y) map (ctxEven D p e b k c D' bits ρ)) (.pair z y)
      (mapCost W) ∧ Built (query W) z := by
  let v := push (.pair x y) map (ctxEven D p e b k c D' bits ρ)
  have h0 := idx 0 (T.pair x y) (env:=v) rfl
  have a := Within.app .lam h0 Within.arg.left
  have b' := Within.app .lam h0 Within.arg.right
  rcases h with rfl | ⟨r,rfl,w⟩
  · exact ⟨.nil,(pair (map_none expand a) b').mono (by unfold mapCost; omega),Or.inl rfl⟩
  · obtain ⟨z,hz,l⟩ := reduce_exp he hc hv hpw w D D' b k bits ρ y
    exact ⟨_,(pair (map_some a hz) b').mono (by unfold mapCost; omega),Or.inr ⟨z,rfl,l⟩⟩

theorem even_run (hp : p.size ≤ W) (he : e ≤ W) (hc : c < e) (hv : c%2 ≠ 1)
    (hpw : (p^e).size ≤ W) (hd' : D'.natAbs.size ≤ W)
    (D : ℤ) (b k : ℕ) (bits : List Bool) (ρ : T) :
    ∃ x y, Within even (push .nil even (ctx D p e b k c D' bits ρ)) (.pair x y)
      (evenCost W b k) ∧ Built (query W) x := by
  let v := push .nil even (ctx D p e b k c D' bits ρ)
  have p8 := idx 8 (num e) (env:=v) rfl
  have p3 := idx 3 (T.pair (num c) (integer D')) (env:=v) rfl
  have a := Within.app .lam p3 Within.arg.left
  have d := nSub (small he) (small (hc.le.trans he)) p8 a
  have n := nSub (small (show e-c ≤ W by omega)) (oneSmall W) d Within.literal
  let u := ctxEven D p e b k c D' bits ρ
  have q := subpower (Fact.out : p.Prime) hpw (show e-c-1+1 ≤ e by omega)
  have p12 := idx 12 (num p) (env:=u) rfl
  have b8 := idx 8 (num b) (env:=u) rfl
  have b7 := idx 7 (num k) (env:=u) rfl
  have b6 := idx 6 (T.bits bits) (env:=u) rfl
  have b4 := idx 4 (T.pair (num c) (integer D')) (env:=u) rfl
  have b0 := idx 0 (num (e-c-1)) (env:=u) rfl
  obtain ⟨x,y,h,l⟩ := UnitRoot.run hp (show e-c-1 ≤ W by omega) q hd' p12
    Within.literal Within.literal (Within.app .lam b4 Within.arg.right) Within.literal b0 b8 b7 b6
  obtain ⟨z,zv,ok⟩ := map_run he hc hv hpw l D D' b k bits ρ y
  exact ⟨z,y,(Within.app .lam n (.app .lam h zv)).mono (by unfold evenCost; omega),ok⟩

end OddPrime
end BitYLocal
#print axioms BitYLocal.OddPrime.even_run
