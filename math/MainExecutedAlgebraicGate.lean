module

public import MainExecutedGateJoin
public import Mathlib.Data.Nat.Size
public import FastEllipticTreeGate

@[expose] public section

/-! Astra 6.2. A single fresh algebraic tape type for all cutoff
levels. A reached gate reads only its actual low or high coordinate. -/
noncomputable section
namespace MainExecutedAlgebraicGate
open Filter Finset Real FifthWindowCase
open FifthIncomingNormalization (M y)
open MainInternalFreshTape
open FifthPrintedGateWiring (TreeResult incompleteTrees globalFactor)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open MainExecutedGateJoin (RatCoins)
open scoped Classical Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

abbrev Low (N i : ℕ) := MainExecutedRationalGate.Tape N (2^i)
abbrev High (N i : ℕ) := FastEllipticTreeGate.GateTape (N^3) N.size (2^baseBits N) (2^i) N.size
abbrev Pair (N i : ℕ) := Low N i × High N i
abbrev Index (N : ℕ) := Fin (firstBits N+1)
abbrev Coins (N : ℕ) := (j : Index N) → Pair N j.val

def localReport (N i : ℕ) (high : Bool) (a : ℕ) (t : Pair N i) : TreeResult a :=
  if high then
    if h : 0<a ∧ a≤N^3 then
      FastEllipticTreeGate.report (fun v=>decide v.Prime) (N^3) N.size (2^baseBits N) (2^i) N.size a h.1 h.2 t.2
    else ⟨none,none⟩
  else MainExecutedRationalGate.report N (2^i) a t.1

def report (N i : ℕ) (high : Bool) (a : ℕ) (t : Coins N) : TreeResult a :=
  if b : i≤firstBits N then localReport N i high a (t ⟨i,Nat.lt_succ_of_le b⟩) else ⟨none,none⟩

theorem bitFit {N a : ℕ} (h : a≤N^3) : a.size≤3*N.size := by
  apply Nat.size_le.mpr
  have upper := Nat.pow_lt_pow_left (Nat.lt_size_self N) (by decide : (3:ℕ)≠0)
  rw [←pow_mul,Nat.mul_comm N.size 3] at upper
  exact h.trans_lt upper

private def failure {a : ℕ} (N y : ℕ) (r : TreeResult a) :=
  globalFactor N (r.report y)=none ∧ ¬∃t,r.tree=some t ∧ SmallPart.safe y t

private theorem tested {A : Type*} [Fintype A] {N y a : ℕ} (f : A→TreeResult a) :
    incompleteTrees N y f=univ.filter (fun t=>failure N y (f t)) := by
  unfold incompleteTrees failure
  exact @Finset.filter_congr_decidable A _ _ _ (fun _ => Classical.propDecidable _)

private theorem takeLeft {A B : Type*} [Fintype A] [Fintype B] {N y a : ℕ} (f : A→TreeResult a)
    (price : 16*(incompleteTrees N y f).card≤Fintype.card A) :
    16*(incompleteTrees N y (fun t : A×B=>f t.1)).card≤Fintype.card (A×B) := by
  have eq : incompleteTrees N y (fun t : A×B=>f t.1)=incompleteTrees N y f ×ˢ univ := by
    ext t
    simp only [incompleteTrees,mem_filter,mem_univ,mem_product,true_and,and_true]
  rw [eq,card_product,card_univ,Fintype.card_prod,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ price

private theorem takeRight {A B : Type*} [Fintype A] [Fintype B] {N y a : ℕ} (f : B→TreeResult a)
    (price : 16*(incompleteTrees N y f).card≤Fintype.card B) :
    16*(incompleteTrees N y (fun t : A×B=>f t.2)).card≤Fintype.card (A×B) := by
  have eq : incompleteTrees N y (fun t : A×B=>f t.2)=univ ×ˢ incompleteTrees N y f := by
    ext t
    simp only [incompleteTrees,mem_filter,mem_univ,mem_product,true_and]
  rw [eq,card_product,card_univ,Fintype.card_prod,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ price

private theorem priceInstance {T : Type*} (i j : Fintype T) {N y a : ℕ} (f : T→TreeResult a) :
    (16*(@incompleteTrees T i a N y f).card≤@Fintype.card T i) →
    (16*(@incompleteTrees T j a N y f).card≤@Fintype.card T j) := by
  rw [Subsingleton.elim i j]
  exact id

private theorem projected {I : Type*} [Fintype I] {A : I→Type*} [∀i,Fintype (A i)] (i : I)
    {N y a : ℕ} (f : A i→TreeResult a)
    (price : 16*(incompleteTrees N y f).card≤Fintype.card (A i)) :
    16*(incompleteTrees N y (fun (t : (j : I)→A j)=>f (t i))).card≤Fintype.card ((j : I)→A j) := by
  rw [tested f] at price
  rw [tested]
  exact coordinatePrice i 16 (fun t=>failure N y (f t)) price

theorem gate (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : PublishedTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(i : ℕ)(high : Bool)(a : ℕ),baseBits N≤ i → i≤firstBits N → 0<a → a≤N^3 →
    (∀p : ℕ,p.Prime → 2^baseBits N<p → p∣a → p≤2^i → ¬NumericalPrimeBands.bad p) →
    16*(incompleteTrees N (2^i) (report N i high a)).card≤Fintype.card (Coins N) := by
  obtain ⟨bmin,ymin,fast⟩ := FastEllipticTreeGate.gateSixteenth rh (publishedFibres lpp) cp elliptic
  obtain ⟨umin,slow⟩ := eventually_atTop.mp (MainExecutedRationalGate.allReports rh (publishedFibres lpp))
  filter_upwards [MainInternalRational.baseTop.eventually_ge_atTop (max bmin (max ymin umin)),
    eventually_gt_atTop (0:ℕ)] with N cut pos
  intro i hi a lower upper apos fit good
  have base : bmin≤2^baseBits N := (le_max_left _ _).trans cut
  have raised := Nat.pow_le_pow_right (by decide : 0<2) lower
  have cy : ymin≤2^i := ((le_max_left _ _).trans ((le_max_right _ _).trans cut)).trans raised
  have cu : umin≤2^i := ((le_max_right _ _).trans ((le_max_right _ _).trans cut)).trans raised
  have loc : 16*(incompleteTrees N (2^i) (localReport N i hi a)).card≤Fintype.card (Pair N i) := by
    cases hi with
    | false =>
      let f := MainExecutedRationalGate.report N (2^i) a
      have b := slow (2^i) cu N a pos apos fit
      exact takeLeft (B:=High N i) f b
    | true =>
      let pp := fun v : ℕ=>decide v.Prime
      let f := FastEllipticTreeGate.report pp (N^3) N.size (2^baseBits N) (2^i) N.size a apos fit
      have b := fast N (N^3) N.size (2^baseBits N) (2^i) a apos fit base cy raised
        (Nat.size_pos.mpr pos) (bitFit fit) good pp (fun _=>rfl)
      have eq : localReport N i true a=(fun t : Pair N i=>f t.2) := by
        funext t
        simp only [localReport,if_true,dif_pos (And.intro apos fit),f,pp]
      rw [eq]
      exact takeRight (A:=Low N i) f b
  let idx : Index N := ⟨i,Nat.lt_succ_of_le upper⟩
  have h := projected (A:=fun j : Index N=>Pair N j.val) idx (localReport N i hi a) loc
  have eq : report N i hi a=(fun t : Coins N=>localReport N i hi a (t idx)) := by
    funext t
    simp only [report,dif_pos upper,idx]
  rw [eq]
  exact priceInstance _ _ _ h

end MainExecutedAlgebraicGate
#print axioms MainExecutedAlgebraicGate.gate
