module

public import BalancedPrimeSquare
public import PhysicalOpenedMetadata
public import EllipticWeightedTriples
public import PhysicalOriginalEpochLaw

@[expose] public section

/-! Astra 6.2. Concrete printed-schedule input family p*q². All
roughness, genus-size and field-metadata conditions are discharged.
The remaining local conditions name the two arithmetic population
estimates and the actual printed separating probe return. -/
noncomputable section
namespace BalancedPrimeSquareEpoch
open Filter Real BalancedPrimeSquare EllipticWeightedTriples
open PhysicalOpenedEpoch PhysicalOpenedMetadata PhysicalReturnedMain PhysicalReturnedSlots
open NativeProbeCheckedFamily PhysicalNativeSetup PhysicalMarkedContinuation NativeMixedLedger
open AuxiliaryPrintedScales AuxiliaryPrintedProfile ActualFieldDegree
open OriginalAuxiliaryPool OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open FifthWindowCase FifthIncomingPublic FifthIncoming IntegerInputScales
open MainPrivateGenusLimit
open FieldIncidences (Form)
open scoped Classical Topology
set_option maxRecDepth 23000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6000

theorem ppos {p q : ℕ} (h : Input p q) : 2<p := by have a:=h.p5;omega
theorem qpos {p q : ℕ} (h : Input p q) : 2<q^2 := by
  exact (by decide : 2<5^2).trans_le (Nat.pow_le_pow_left h.q5 2)
theorem pos {p q : ℕ} (h : Input p q) : 0<p*q^2 := Nat.mul_pos h.pp.pos (Nat.pow_pos h.qp.pos)

theorem returned (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct cs : ℝ} (tp : 0<ct) (cp : 0<cs)
    (lenstra : FastEllipticWeightedSource.WeightedClasses ct cs) (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (p q : ℕ),p*q^2=N → ∀h : Input p q,
    letI : Fact (2<p) := ⟨ppos h⟩
    letI : Fact (2<q^2) := ⟨qpos h⟩
    letI : NeZero (p*q^2) := ⟨(pos h).ne'⟩
    ∀(n m : ℕ)(S : Seeds (p*q^2) n m)(dn : n+2=mainDegree (p*q^2)) (dm : m+2=degree d (p*q^2))
      (a : FieldDraw) (as : List FieldDraw) (su : mainSupport (p*q^2) n a)
      (sa : ∀x∈as,auxSupport (p*q^2) m x) {f : Form (n+2)} {fs : List (Form (m+2))}
      (ran : execute (physical (N:=p*q^2) S.mainBase.form) (physical (N:=p*q^2) S.auxBase.form) a as=.row (f,fs)),
    as.length=(p*q^2).size → ¬PhysicalFieldsSupply.loss S dn (pos h) a as →
    ∀ probes : Probes (initializedPool (P S dm a as sa ran)) (X S dn a reserve) (xm S dn a as su ran reserve),
    let Fam:=F S dn dm a as su sa ran reserve probes
    Counts Fam → ∀ (draw : Drawn Fam) (usable : Separates Fam),
    let checked:=C S dn dm a as su sa ran reserve probes draw usable
    (1/768:ℝ)≤factorMass Fam checked.guard checked.book checked.usable (initializedPool (P S dm a as sa ran)).fields
      (X S dn a reserve) (KalaiOuterAcceptance.scale_covers (p*q^2)) := by
  obtain ⟨positive,models⟩:=EllipticWeightedTriples.published tp cp lenstra
  filter_upwards [PhysicalOpenedEpoch.original rh grh lpp positive models reserve rp 10,PhysicalOpenedMetadata.actual]
    with N epoch sizes
  intro p q eq h
  letI : Fact (2<p) := ⟨ppos h⟩
  letI : Fact (2<q^2) := ⟨qpos h⟩
  letI : NeZero (p*q^2) := ⟨(pos h).ne'⟩
  intro n m S dn dm a as su sa f fs ran len no probes Fam counts draw use book
  subst N
  obtain ⟨odd,cop,nc,card⟩:=arithmetic h
  have «meta»:=sizes n m S dn dm a as su sa ran len reserve probes counts
  have result:=epoch odd (rough h) p (q^2) rfl cop (pos h) nc S dn dm a as su sa ran no probes «meta» draw use
  have kk : (0:ℝ)<squareMapCard (p*q^2) := Nat.cast_pos.mpr (squareMapCard_positive (pos h))
  have floor := one_div_le_one_div_of_le kk (Nat.cast_le.mpr card : (squareMapCard (p*q^2):ℝ)≤(192:ℝ))
  apply le_trans _ result
  calc (1/768:ℝ) = (1/((192:ℕ):ℝ))*(1/4) := by norm_num
       _ ≤ _ := mul_le_mul_of_nonneg_right floor (by norm_num)

end BalancedPrimeSquareEpoch
#print axioms BalancedPrimeSquareEpoch.returned
