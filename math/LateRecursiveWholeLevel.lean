module

public import LateRecursiveBandAssembly

@[expose] public section

/-! Astra 6.2. Original-law recurrence over the entire next native level, including primes that skip its active band. -/
noncomputable section
namespace LateRecursiveWholeLevel
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape
open LateInternalProfile LateInternalGeometry LateInternalPhysicalExchange
open LateRecursiveAccounting LateRecursiveBandAssembly MainPrintedCapPartition
open MainPrivateGenusLimit (Rough)
open FifthIncomingPublic (BaseFamily markedMean)
open scoped Classical Topology BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

theorem carryEq {k N n : ℕ} (e : ℕ) (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Bad k N) (u : Sampler) :
    total (cut k N e) u f (extend e large f bad)=total (cut k N e) u f bad := by
  unfold total bandMass
  apply sum_congr rfl
  intro p hp
  have cap : p≤2^cut k N e := (mem_Ioc.mp (mem_filter.mp hp).1).2
  by_cases h:p∈pool k N
  · simp only [label,dif_pos h,extend,if_pos cap]
  · simp only [label,dif_neg h]

def harmonicAt (e : ℕ) : ℝ := 1+log ((2^e:ℕ):ℝ)
def numericalRate (N : ℕ) : ℝ := 3*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8)

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,let e:=levelBits k N (j+1)
    ∀[NeZero N],Odd N → Rough N → ∀n,n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) → ∀bad : Bad k N,
    let u:=originalSampler k N large
    let ec:=total (cut k N e) u F.form bad
    total e u F.form (extend e large F.form bad)≤ec+numericalRate N+
      |LateInternalPhysicalOwnPrice.directRate N| *harmonicAt e+
      ((e-cut k N e:ℕ):ℝ)*inherited N ec (harmonicAt (cut k N e)) := by
  filter_upwards [piece late rh grh,LateRecursiveNumerical.original late rh,
    reserveReady late,LateInternalDepths.all late] with N band num ready levels
  intro j e nz odd rough n dn b irr mon bd F large env bad u ec
  let c:=cut k N e
  let g := label u F.form (extend e large F.form bad)
  let w := label u F.form (LateRecursiveNumerical.numerical (k:=k) (N:=N))
  let rate := LateInternalPhysicalOwnPrice.directRate N
  let cost := inherited N ec (harmonicAt c)
  let bars := Ico c e
  have drops := stepDrop late ready.1 (levels j).1 ready.2.1
  have oct (a : ℕ) (ha : a∈bars) :
      (∑p∈MainNativeBandCalibration.parentBand a,g p)≤
        (∑p∈MainNativeBandCalibration.parentBand a,(w p+|rate| *(1/(p:ℝ))))+cost := by
    apply (band j odd rough a ha n dn irr mon bd F large env bad).trans
    apply add_le_add_left
    apply sum_le_sum
    intro p _
    exact add_le_add_right ((div_le_div_of_nonneg_right (le_abs_self rate) (Nat.cast_nonneg p)).trans_eq (by ring)) _
  have sum := sum_le_sum (s:=bars) oct
  simp only [sum_add_distrib,←mul_sum] at sum
  have count : (∑_a∈bars,cost)=((e-c:ℕ):ℝ)*cost := by simp [bars,nsmul_eq_mul]
  rw [count,octaves drops.2.1 g,octaves drops.2.1 w] at sum
  have paid := (num e n dn large F.form)
  have recp := mul_le_mul_of_nonneg_left (reciprocal drops.2.1) (abs_nonneg rate)
  have active : bandMass c e g≤numericalRate N+|rate| *harmonicAt e+((e-c:ℕ):ℝ)*cost :=
    sum.trans (add_le_add_left (add_le_add paid recp) _)
  have join := add_le_add_right active ec
  rw [show ec=bandMass (lower k N) c g from (carryEq e large F.form bad u).symm] at join
  rw [split drops.1 drops.2.1] at join
  have exactCarry : bandMass (lower k N) c g=ec := carryEq e large F.form bad u
  rw [exactCarry] at join
  exact join.trans_eq (by ring)

end LateRecursiveWholeLevel
set_option linter.hashCommand false in
#print axioms LateRecursiveWholeLevel.original
