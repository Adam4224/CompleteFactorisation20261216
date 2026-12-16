module

public import LateRecursiveTree
public import LateRecursiveContraction

@[expose] public section

/-! Astra 6.2. Cumulative original marked bad-descendant mass for the actual input-dependent tree at every limiting main level. -/
noncomputable section
namespace LateRecursiveTreePrice
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule LateInternalGeometry LateInternalPhysicalExchange
open NativeLateMainRootTape LateRecursiveAccounting LateRecursiveBandAssembly LateRecursiveTree
open MainPrivateGenusLimit (Rough)
open FifthIncomingPublic (BaseFamily)
open scoped Classical Topology BigOperators
set_option maxRecDepth 22000
set_option maxHeartbeats 6800000

theorem cumulative {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀n,n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) → ∀j : ℕ,
    total (levelBits k N (j+1)) (originalSampler k N large) F.form (tree (k:=k) large F.form N.size.size j)≤(D N)^(-3*B N) := by
  filter_upwards [LateRecursiveContraction.original late rh grh,LateRecursiveTerminal.terminal late,
    LateRecursiveRates.multiplier,geometry] with N step terminal mult geom
  intro nz odd rough n dn b irr mon bd F large env j
  let d:=D N
  let g:=d^40
  let R:=d^(-(13/4:ℝ)*B N)
  let u:=originalSampler k N large
  have dp : 0<d := zero_lt_one.trans_le geom.1
  have g1 : 1≤g := one_le_pow₀ (n := _) geom.1
  have R0 : 0≤R := rpow_nonneg dp.le _
  have finite (h a : ℕ) (ends : N.size.size≤a+1+h) :
      total (levelBits k N (a+1)) u F.form (tree (k:=k) large F.form h a)≤(h:ℝ)*g^h*R := by
    induction h generalizing a with
    | zero =>
      have endAt:=terminal.2 (a+1) (by omega)
      rw [endAt]
      simp [total,MainPrintedCapPartition.bandMass,PrimeCharacteristic.primes,lower]
    | succ h ih =>
      have next:=ih (a+1) (by omega)
      have parent:=step a odd rough n dn irr mon bd F large env (tree (k:=k) large F.form h (a+1))
      change total (levelBits k N (a+1)) u F.form (tree (k:=k) large F.form (h+1) a)≤
        g*total (levelBits k N ((a+1)+1)) u F.form (tree (k:=k) large F.form h (a+1))+R at parent
      have paid:=parent.trans (add_le_add_left (mul_le_mul_of_nonneg_left next (zero_le_one.trans g1)) R)
      have one : R≤g^(h+1)*R := le_mul_of_one_le_left R0 (one_le_pow₀ (n := _) g1)
      apply paid.trans
      rw [Nat.cast_add_one,pow_succ] at *
      nlinarith only [one]
  have bound := finite N.size.size j (by omega)
  exact bound.trans ((mul_le_mul_of_nonneg_right mult R0).trans_eq (by
    change (D N)^(B N/4)*(D N)^(-(13/4:ℝ)*B N)=(D N)^(-3*B N)
    rw [←rpow_add dp];congr 1;ring))

end LateRecursiveTreePrice
set_option linter.hashCommand false in
#print axioms LateRecursiveTreePrice.cumulative
