module

public import LatePrivateCutoffs
public import PrivateExecutedScreenTape
public import NativeLateMainIncoming
public import FastEllipticTargetTree

@[expose] public section

/-! Astra 6.2. The five private screens use the actual late break between
the base and fast recognizers. Repackage their verified combined tree
for the unchanged state transition and quota comparison. -/
noncomputable section
namespace LatePrivateReports
open Filter Finset FifthWindowCase MainRoutedSchedule
open MainPrivateScreenReports (Report cutoff Safe Merged advance State)
open MainPrivateScreenScan (NumericalReports safeAlong printedOrder)
open PrivateWindowPopulations PrivateWindowMinimum
open FastEllipticTreeGate (GateTape baseTree fastTree combined)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 5100000

abbrev Coins (k N : ℕ) (j : Fin 5) :=
  GateTape N N.size (LatePrivateCutoffs.baseCutoff k N j) (cutoff N j) N.size

def neutral (a : ℕ) (ap : 0<a) : SmallPart.Tree a :=
  if h : a=1 then h ▸ SmallPart.Tree.one else .exhausted a (by omega)

private theorem extractCast {a b : ℕ} (e : a=b) (y : ℕ) (t : SmallPart.Tree a) :
    SmallPart.extract y (e ▸ t)=SmallPart.extract y t := by cases e; rfl

theorem neutralExtract (a : ℕ) (ap : 0<a) (y : ℕ) :
    SmallPart.extract y (neutral a ap)=([],a) := by
  unfold neutral
  split
  · rename_i h
    subst a
    rfl
  · rfl

def stamp (N : ℕ) (j : Fin 5) {a : ℕ} (ap : 0<a) (t : SmallPart.Tree a) : Report N j a :=
  ⟨neutral a ap,(congrArg Prod.snd (neutralExtract a ap (MainPrivateScreenReports.baseCutoff N j))).symm ▸ t⟩

private theorem stampExtract (N : ℕ) (j : Fin 5) {a : ℕ} (ap : 0<a) (t : SmallPart.Tree a) :
    SmallPart.extract (cutoff N j) (Merged (stamp N j ap t))=SmallPart.extract (cutoff N j) t := by
  have b : MainPrivateScreenReports.baseCutoff N j≤cutoff N j := min_le_right _ _
  rw [Merged,FastEllipticMergedReport.extraction b]
  simp only [stamp,extractCast,neutralExtract,List.nil_append]

private theorem stampSafe (N : ℕ) (j : Fin 5) {a : ℕ} (ap : 0<a) (t : SmallPart.Tree a) :
    Safe (stamp N j ap t) ↔ SmallPart.safe (cutoff N j) t := by
  let S:=stamp N j ap t
  have b : MainPrivateScreenReports.baseCutoff N j≤cutoff N j := min_le_right _ _
  change SmallPart.safe (cutoff N j) S.fast ↔ _
  refine (FastEllipticMergedReport.completeness b S.base S.fast).symm.trans ?_
  change SmallPart.safe (cutoff N j) (Merged S) ↔ _
  simp only [←SmallPart.completeIff,S,stampExtract]

/-- These are the two actual tree executions. The following adapter
retains their factors and their unresolved positive residual. -/
def tree (k N : ℕ) (j : Fin 5) (a : ℕ) (ap : 0<a) (t : Coins k N j) : SmallPart.Tree a :=
  if h : a≤N then
    combined (fun p=>decide p.Prime) N N.size (LatePrivateCutoffs.baseCutoff k N j) (cutoff N j) N.size a ap h t
  else neutral a ap

def report (k N : ℕ) (j : Fin 5) (a : ℕ) (ap : 0<a) (t : Coins k N j) : Report N j a :=
  stamp N j ap (tree k N j a ap t)

theorem extracts (k N : ℕ) (j : Fin 5) {a : ℕ} (s : State a) (t : Coins k N j) :
    ((advance s (report k N j s.remaining s.remaining_pos t)).factors,
      (advance s (report k N j s.remaining s.remaining_pos t)).remaining)=
      let T:=SmallPart.extract (cutoff N j) (tree k N j s.remaining s.remaining_pos t)
      (s.factors++T.1,T.2) := by
  change (s.factors++(SmallPart.extract (cutoff N j)
    (Merged (stamp N j s.remaining_pos (tree k N j s.remaining s.remaining_pos t)))).1,
    (SmallPart.extract (cutoff N j)
    (Merged (stamp N j s.remaining_pos (tree k N j s.remaining s.remaining_pos t)))).2)=_
  rw [stampExtract]

theorem safe_iff (k N : ℕ) (j : Fin 5) {a : ℕ} (ap : 0<a) (t : Coins k N j) :
    Safe (report k N j a ap t) ↔ SmallPart.safe (cutoff N j) (tree k N j a ap t) := stampSafe _ _ _ _

theorem domain {k : ℕ} (indexed : 15≤k) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀j : Fin 5,L≤LatePrivateCutoffs.baseCutoff k N j := by
  filter_upwards [PrivateExecutedNumerical.domain L] with N old
  intro j
  have mono := NativeLateMainIncoming.baseMonotone indexed N
  have b : FifthChildSchedule.algebraicBase N≤LatePrivateCutoffs.base k N := by
    rw [LatePrivateCutoffs.base_eq,←NativeLateMainSchedule.terminal]
    exact Nat.pow_le_pow_right (by decide) mono
  exact (old j).trans (min_le_min b le_rfl)

theorem price {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(mask : Mask N)(z : KalaiClassLaw.Reduced N),z∈represented mask →
    ∀(j : Fin 5)(a : ℕ)(ap : 0<a),a∣z.a →
    2^(128*N.size)*((univ : Finset (Coins k N j)).filter (fun t=>¬Safe (report k N j a ap t))).card
      ≤(4*N.size)*Fintype.card (Coins k N j) := by
  obtain ⟨bmin,ymin,law⟩:=FastEllipticTargetTree.combinedDyadic rh (publishedFibres lpp) cp models
  filter_upwards [domain indexed (max bmin ymin),eventually_ge_atTop (4:ℕ)] with N cuts large
  intro mask z hz j a ap div
  have zn : z.a≤N := by
    have sq : z.a^2≤4*N := z.leading_square_bound
    by_contra! h
    nlinarith only [sq,Nat.mul_le_mul large (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
  have fit := (Nat.le_of_dvd z.positive div).trans zn
  have lo := (le_max_left bmin ymin).trans (cuts j)
  have baseLe : LatePrivateCutoffs.baseCutoff k N j≤cutoff N j := min_le_right _ _
  have hi := ((le_max_right bmin ymin).trans (cuts j)).trans baseLe
  let test := fun p : ℕ=>decide p.Prime
  have tail := law N N.size (LatePrivateCutoffs.baseCutoff k N j) (cutoff N j) N.size a ap fit lo hi baseLe
    (Nat.size_pos.mpr (by omega)) (fun q qp _ qd _=>PrivateExecutedNumerical.ordinary mask z hz q qp (qd.trans div)) test
    (fun _=>rfl)
  have same (t : Coins k N j) : Safe (report k N j a ap t) ↔
      SmallPart.safe (cutoff N j) (combined test N N.size (LatePrivateCutoffs.baseCutoff k N j) (cutoff N j) N.size a ap fit t) := by
    rw [safe_iff,tree,dif_pos fit]
  have eqCount : ((univ : Finset (Coins k N j)).filter (fun t=>¬ Safe (report k N j a ap t))).card =
      SmallFactorTreePrice.count (fun t=>¬SmallPart.safe (cutoff N j)
        (combined test N N.size (LatePrivateCutoffs.baseCutoff k N j) (cutoff N j) N.size a ap fit t)) := by
    unfold SmallFactorTreePrice.count
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and,same]
  rw [eqCount]
  exact tail.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.size_le_size fit)))

abbrev Table (k N : ℕ) := PrivateScreenTape.Table (Coins k N)

def reports (k N : ℕ) (t : Table k N) : NumericalReports N :=
  PrivateScreenTape.reportsView (report k N) t

instance inhabited (k N : ℕ) : Nonempty (Table k N) := by infer_instance

theorem jointPrice {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(mask : Mask N)(z : KalaiClassLaw.Reduced N),z∈represented mask →
    ∀s : State z.a,
    2^(128*N.size)*((univ : Finset (Table k N)).filter
      (fun t=>¬safeAlong (reports k N t) printedOrder s)).card≤20*N.size*Fintype.card (Table k N) := by
  filter_upwards [price indexed rh lpp cp models] with N each
  intro mask z hz s
  exact PrivateScreenTape.twentyTimes (report k N) z.positive (each mask z hz) s

end LatePrivateReports
set_option linter.hashCommand false in
#print axioms LatePrivateReports.extracts
set_option linter.hashCommand false in
#print axioms LatePrivateReports.jointPrice
