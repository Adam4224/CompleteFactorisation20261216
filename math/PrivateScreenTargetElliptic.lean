module

public import PrivateExecutedScreenTape
public import PrivateExecutedTargetElliptic

@[expose] public section

/-! Astra 6.2. The original five private screens and their launch
probability use a single central elliptic order estimate. -/
noncomputable section
namespace PrivateScreenTargetElliptic
open PrivateExecutedScreenTape FastEllipticTargetOnly
open Filter Finset PrivateWindowPopulations PrivateWindowMinimum
open MainPrivateScreenReports MainPrivateScreenScan
open CantorPointCountFibres KalaiClassLaw
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem numericalFailure (rh : RiemannHypothesis) (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c)
    (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(mask : Mask N)(z : Reduced N),z∈represented mask →
    ∀s : State z.a,
    2^(128*N.size)*(unsafeTapes (N:=N) s).card≤20*N.size*Fintype.card (Coins N) := by
  filter_upwards [PrivateExecutedTargetElliptic.price rh lpp cp models] with N each
  intro mask z hz s
  exact PrivateScreenTape.twentyTimes (PrivateExecutedNumerical.positiveReport N) z.positive
    (each mask z hz) s

theorem printedLaunch (rh : RiemannHypothesis) (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c)
    (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(mask : Mask N)(z : Reduced N),z∈represented mask →
    ∀(caps : Caps)(used : Counts)(s : State z.a),
    (∀j,used.visits j<caps.visits j) → used.launches<caps.launches →
    let fails := (univ : Finset (Coins N)).filter (fun t=>¬launched caps used s t)
    2^(128*N.size)*fails.card≤20*N.size*Fintype.card (Coins N) ∧
    15*Fintype.card (Coins N)≤16*((univ : Finset (Coins N)).filter (launched caps used s)).card := by
  filter_upwards [numericalFailure rh lpp cp models,MainPrivateScreenRepresented.eventually_covered_norm]
    with N price clean
  intro mask z hz caps used s room other fails
  have sub : fails⊆unsafeTapes (N:=N) s := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro safe
    exact (mem_filter.mp ht).2
      (printed_scan_clean caps (reports N t) (clean mask z hz) used s room other safe)
  have debit := (Nat.mul_le_mul_left _ (card_le_card sub)).trans (price mask z hz s)
  refine ⟨debit,?_⟩
  have one := PrivateScreenTape.sixteenth (b:=N.size) debit
  have both := card_filter_add_card_filter_not (s:=(univ : Finset (Coins N)))
    (p:=launched caps used s)
  rw [card_univ] at both
  change _ + fails.card = _ at both
  omega

end PrivateScreenTargetElliptic
#print axioms PrivateScreenTargetElliptic.numericalFailure
#print axioms PrivateScreenTargetElliptic.printedLaunch
