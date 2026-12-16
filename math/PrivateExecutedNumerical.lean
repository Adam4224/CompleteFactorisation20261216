module

public import MainPrivateScreenRepresented
public import Mathlib.Data.Nat.Size
public import RoutedExecutedChildren
public import FifthNumericalDebit
public import FastEllipticWeightedSource

@[expose] public section

/-! Astra 6.2. On actual positive private residuals each successive
base and fast tree uses independent finite coins at the printed cutoff.
Represented norms supply the numerical-prime hypothesis for all their divisors. -/
noncomputable section
namespace PrivateExecutedNumerical
open Filter Finset FifthWindowCase MainRoutedSchedule MainPrivateScreenReports
open PrivateWindowPopulations PrivateWindowMinimum
open FastEllipticTreeGate (GateTape baseTree fastTree)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev Coins (N : ℕ) (j : Fin 5) := GateTape N N.size (baseCutoff N j) (cutoff N j) N.size

def fallback (a : ℕ) (ap : 0<a) : SmallPart.Tree a :=
  if h : a=1 then h ▸ SmallPart.Tree.one else .exhausted a (by omega)

def positiveReport (N : ℕ) (j : Fin 5) (a : ℕ) (ap : 0<a) (t : Coins N j) : Report N j a :=
  if h : a≤N then
    let b := baseTree N (baseCutoff N j) N.size a ap h t.1
    let m := (SmallPart.extract (baseCutoff N j) b).2
    let pos : 0<m := FastEllipticMergedReport.residualPositive _ b
    let fit : m≤N := (Nat.le_of_dvd ap (FastEllipticMergedReport.residualDvd _ b)).trans h
    ⟨b,fastTree (fun p=>decide p.Prime) N N.size (cutoff N j) N.size m pos fit t.2⟩
  else
    let b := fallback a ap
    ⟨b,fallback _ (FastEllipticMergedReport.residualPositive _ b)⟩

theorem domain (k : ℕ) : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,k≤baseCutoff N j := by
  filter_upwards [FifthNumericalDebit.bitsTop.eventually_ge_atTop (36*k),RoutedExecutedChildren.levels] with N large levels
  intro j
  obtain ⟨lo,hi,top⟩:=levels j
  have kt : 36*k≤topBits N := large.trans (lo.trans (hi.trans top))
  have mult : 0<(j.val+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  have g : k≤tagBits N j := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<36)).mpr
    rw [Nat.mul_comm k 36]
    exact kt.trans (Nat.le_mul_of_pos_left _ mult)
  have b : k≤baseBits N := by omega
  exact le_min (b.trans (Nat.lt_two_pow_self (n := _)).le) (g.trans (Nat.lt_two_pow_self (n := _)).le)

theorem ordinary {N : ℕ} (mask : Mask N) (z : KalaiClassLaw.Reduced N) (hz : z∈represented mask)
    (q : ℕ) (qp : q.Prime) (d : q∣z.a) : ¬NumericalPrimeBands.bad q := by
  obtain ⟨x,prod⟩:=(mem_filter.mp hz).2
  rw [prod] at d
  obtain ⟨p,hp,div⟩:=(qp.prime.dvd_finsetProd_iff id).mp d
  obtain ⟨i,_,h⟩:=mem_biUnion.mp hp
  have u : p∈usable mask i := (mem_powersetCard.mp (x.2 i).property).1 h
  have pp := (FifthIncoming.sourcePrimeData (mem_filter.mp u).1).1
  have eq : q=p := ((Nat.dvd_prime pp).mp div).resolve_left qp.ne_one
  exact eq ▸ (mem_filter.mp u).2.2.2

theorem price (rh : RiemannHypothesis) (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c)
    (models : PublishedTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(mask : Mask N)(z : KalaiClassLaw.Reduced N),z∈represented mask →
    ∀(j : Fin 5)(a : ℕ)(ap : 0<a),a∣z.a →
    2^(128*N.size)*((univ : Finset (Coins N j)).filter (fun t=>¬ Safe (positiveReport N j a ap t))).card
      ≤(4*N.size)*Fintype.card (Coins N j) := by
  obtain ⟨bmin,ymin,law⟩:=FastEllipticTreeGate.combinedDyadic rh (publishedFibres lpp) cp models
  filter_upwards [domain (max bmin ymin),eventually_ge_atTop (4:ℕ)] with N cuts large
  intro mask z hz j a ap div
  have zn : z.a≤N := by
    have sq : z.a^2≤4*N := z.leading_square_bound
    by_contra! h
    nlinarith only [sq,Nat.mul_le_mul large (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
  have fit := (Nat.le_of_dvd z.positive div).trans zn
  have lo := (le_max_left bmin ymin).trans (cuts j)
  have baseLe : baseCutoff N j≤cutoff N j := min_le_right _ _
  have hi := ((le_max_right bmin ymin).trans (cuts j)).trans baseLe
  let test := fun p : ℕ=>decide p.Prime
  have tail := law N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit lo hi baseLe
    (Nat.size_pos.mpr (by omega)) (fun q qp _ qd _=>ordinary mask z hz q qp (qd.trans div)) test (fun _=>rfl)
  have same (t : Coins N j) : Safe (positiveReport N j a ap t) ↔
      SmallPart.safe (cutoff N j) (FastEllipticTreeGate.combined test N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit t) := by
    have eq : Merged (positiveReport N j a ap t)=FastEllipticTreeGate.combined test N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit t := by
      simp only [positiveReport,dif_pos fit]
      rfl
    rw [←eq]
    exact (FastEllipticMergedReport.completeness baseLe _ _).symm
  have eqCount : ((univ : Finset (Coins N j)).filter (fun t=>¬Safe (positiveReport N j a ap t))).card =
      SmallFactorTreePrice.count (fun t=>¬SmallPart.safe (cutoff N j) (FastEllipticTreeGate.combined test N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit t)) := by
    unfold SmallFactorTreePrice.count
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and,same]
  rw [eqCount]
  exact tail.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.size_le_size fit)))

end PrivateExecutedNumerical
#print axioms PrivateExecutedNumerical.price
