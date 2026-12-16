module

public import MainRoutedOwnPairParameters
public import MainOuterReferences

@[expose] public section

/-! Astra 6.2. Typical unmarked proxies and a common scalar density
reference on the exact first-three-source populations. -/
noncomputable section
namespace MainRoutedOwnCenter
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule hiding radius
open MainInternalRational MainInternalPhysicalEndpoint
open MainRoutedOwnPoint MainRoutedOwnNative MainRoutedOwnPair OriginalMainLocalCount OriginalMainCalibration
open FifthOwnRationalPopulation (fieldHeight)
open scoped Classical Topology BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

def proxy (N n : ℕ) (win : Fin 5) (Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : ℝ :=
  ordinary N n win Q r f v a-residual N n win Q r f v a

def bad (N n : ℕ) (Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : Prop :=
  OriginalMainScalarTypical.bad N (step Q r v) (radius N Q r v)
    (FifthOwnFieldCount.fieldValue n Q r f v a)

def cap (N : ℕ) : ℝ := (D N)^(17000:ℝ)

theorem point (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (win : Fin 5) (p Q r : ℕ),
    win.val<3 → Tagged N win p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ),v∈MainRoutedRaw.rationalPoints N win p Q r →
    let d := density N win Q r v
    ∀a, |residual N n win Q r f v a|≤1 ∧
      0≤proxy N n win Q r f v a ∧ proxy N n win Q r f v a≤cap N*d ∧
      (¬bad N n Q r f v a → |proxy N n win Q r f v a-d|≤(D N)^(-(1/4:ℝ))*d) := by
  filter_upwards [MainRoutedMarked.nonzeroRoute,OriginalMainProxyCap.point rh 1 zero_lt_one,
    OriginalMainScalarTypical.arithmetic rh grh 1 zero_lt_one,OriginalMainPhysicalVolume.integerSize,
    OriginalMainLocalCount.scalarPrices] with N ranges bound typical integers prices
  intro n win p Q r early tag hQ hr f v hv d a
  let e := levelBits N (route win)
  let O : Mode e (next N e (61/50)) 1 zero_lt_one := .ordinary
  let h := step Q r v
  let b := v.2
  let t := (v.1:ℝ)/v.2
  obtain ⟨elo,ehi,enext,_⟩ := ranges win early
  obtain ⟨_,_,_,bL,bU,t0,tU,hp,hV,_⟩ := geometryAt tag.1 hQ hr hv
  have t1 : t≤1 := tU.trans (by norm_num)
  have qE : (1:ℕ)≤2^e := Nat.pow_pos (by decide)
  have hw : (1:ℕ)≤2*(internalWidth N e)^2 := by
    have vP : 0< internalWidth N e := Nat.pow_pos (by decide)
    have p : 0<2*(internalWidth N e)^2 := Nat.mul_pos (by decide) (Nat.pow_pos vP)
    exact p
  have hN := (integers e h 1 (61/50) elo ehi (by norm_num) (by norm_num) enext hp hV
    (by decide) hw).1
  have rx : ShortScorePhysicalWidth.outer N 1 (step Q r v) b t=radius N Q r v := rfl
  have rh₀ : h=step Q r v := rfl
  let m := FifthOwnFieldCount.fieldValue n Q r f v a
  have z := bound e 1 h b (61/50) t O elo ehi (by norm_num) (by norm_num) enext
    (by decide) qE hp hV hN bL bU t0 t1 m
  have localRef : PhysicalPointTest.ref O.ask ⌊radius N Q r v⌋₊ (step Q r v)=d :=
    ref_eq N win Q r v
  have localRead (i : ℕ) : (PhysicalPointTest.test O.ask).read i=
      ScalarPopulations.ordinary (childCeiling N win) i := read_eq N win i
  simp only [rx,rh₀,localRef,localRead] at z
  change |residual N n win Q r f v a|≤1 ∧ 0≤proxy N n win Q r f v a ∧
    proxy N n win Q r f v a≤2*(h.size:ℝ)*exp (4+32*257*L N)*d at z
  have d0 : 0≤d := (PhysicalPointTest.refNonneg (request N win) ⌊radius N Q r v⌋₊ h).trans_eq (ref_eq N win Q r v)
  refine ⟨z.1,z.2.1,z.2.2.trans (mul_le_mul_of_nonneg_right (prices.2.2 h hN) d0),?_⟩
  intro good
  have fit := typical e 1 h b (61/50) t O elo ehi (by norm_num) (by norm_num) enext
    (by decide) qE hp hV hN bL bU t0 t1 m good
  simp only [OriginalMainProxyRadial.read,rx,rh₀,localRef,localRead] at fit
  exact fit

private theorem lowStep {N p Q r : ℕ} {win : Fin 5} (pp : p.Prime)
    (hQ : Q∈fieldPrimes (fieldHeight N)) (hr : r∈offsets (fieldHeight N))
    {v : ℕ×ℕ} (hv : v∈MainRoutedRaw.rationalPoints N win p Q r) :
    ((fieldHeight N:ℝ)*sourceWidth N win)/8≤step Q r v := by
  obtain ⟨_,_,_,_,_,k,hk,eq⟩ := FifthOwnRationalPopulation.physical pp.pos hQ hr hv
  have kl := (tagData (q:=1) pp.pos hk).2.1
  have eqI : (Q:ℤ)*v.1+((p*k:ℕ):ℤ)=(r:ℤ)*v.2 := by exact_mod_cast eq
  have mulEq : FifthSourceIdealPair.multiplier Q r v= -2*((p*k:ℕ):ℤ) := by
    unfold FifthSourceIdealPair.multiplier
    linarith only [eqI]
  have eqh : step Q r v=2*(p*k) := by
    rw [step,mulEq,Int.natAbs_mul]
    rfl
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
  rw [eqh]
  have price : (fieldHeight N:ℝ)*sourceWidth N win≤16*((p:ℝ)*k) := by exact_mod_cast kl
  push_cast
  linarith only [price]

theorem compare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (win : Fin 5) (p Q r : ℕ),
    win.val<3 → Tagged N win p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (v w : ℕ×ℕ),v∈MainRoutedRaw.rationalPoints N win p Q r →
    w∈MainRoutedRaw.rationalPoints N win p Q r →
    density N win Q r w≤AuxiliaryOuterBand.factor 1*density N win Q r v := by
  filter_upwards [MainRoutedMarked.nonzeroRoute,MainOuterReferences.original rh grh 1 zero_lt_one,
    OriginalMainPhysicalVolume.integerSize,FifthOwnSeparated.coefficientPrices] with N ranges comp integers coeff
  intro win p Q r early tag hQ hr v w hv hw
  let e := levelBits N (route win)
  let O : Mode e (next N e (61/50)) 1 zero_lt_one := .ordinary
  obtain ⟨elo,ehi,enext,_⟩ := ranges win early
  let site (z : ℕ×ℕ) (hz : z∈MainRoutedRaw.rationalPoints N win p Q r) :
      AuxiliaryOuterReferences.Site (fieldHeight N) (sourceWidth N win) := by
    let g := @geometryAt N p Q r win tag.1 hQ hr z hz
    exact ⟨step Q r z,z.2,(z.1:ℝ)/z.2,g.2.2.2.2.2.2.2.1,@lowStep N p Q r win tag.1 hQ hr z hz,
      g.2.2.2.2.2.2.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1, g.2.2.2.2.2.2.1.trans (by norm_num)⟩
  let u : AuxiliaryOuterReferences.Site (fieldHeight N) (internalWidth N e) := site v hv
  let z : AuxiliaryOuterReferences.Site (fieldHeight N) (internalWidth N e) := site w hw
  have hk : (1:ℕ)≤2*(internalWidth N e)^2 :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hN := (integers e u.h 1 (61/50) elo ehi (by norm_num) (by norm_num) enext
    u.pos u.high (by decide) hk).1
  have price := comp e 1 (61/50) u z O elo ehi (by norm_num) (by norm_num) enext
    (by decide) (Nat.pow_pos (by decide)) hN coeff.2.2.1
  change PhysicalPointTest.ref (request N win) ⌊radius N Q r w⌋₊ (step Q r w)≤
    AuxiliaryOuterBand.factor 1*PhysicalPointTest.ref (request N win) ⌊radius N Q r v⌋₊ (step Q r v) at price
  simpa only [ref_eq] using price

end MainRoutedOwnCenter
#print axioms MainRoutedOwnCenter.point
#print axioms MainRoutedOwnCenter.compare
