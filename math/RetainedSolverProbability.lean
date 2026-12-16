module

public import RetainedPrintedSolver
public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. The printed public marked solve, on its fair bits, has
the original multiplicative success reserve required by the epoch. -/
noncomputable section
namespace RetainedPrintedSolver
open Finset KalaiCompositeRow KalaiCompositeHalving
open MainPrivateStoppedDriver RamifiedTranslation
open RetainedMatrixCompact SparseFiniteSolver
open scoped Classical BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] {Payload : Type*}
variable {F B Aux : Type*} {K Atom Probe : F→Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable (pages : ℕ) (tapes : PublicTapes u v Payload) (shared : Classes u v)
  (ends : Fin (printedRaw (u*v)) → Classes u v)
variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe)
  (Aux:=Aux) (Observed pages tapes shared ends))

theorem success_fraction (ready : I.Ready) (rows : (Observed pages tapes shared ends).result=.rows)
    (high : Finset I.Columns) (pivot : high→I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0)
    (room : 8*(Fintype.card I.Columns-high.card) ≤ (printedCaps (u*v) pages).rows) :
    (105/128:ℝ) ≤
      PrivateVirtualUniform.prob (fun t : RawTape pages tapes shared ends I=>
        printedRun pages tapes shared ends I ready rows t≠none) := by
  let q := 16*Fintype.card I.Rows
  let m := (printedCaps (u*v) pages).rows
  let d := Fintype.card I.Columns-high.card
  let b := Fintype.card I.SolverBits
  let all := Fintype.card (RawTape pages tapes shared ends I)
  let wins := events (fun t : RawTape pages tapes shared ends I=>printedRun pages tapes shared ends I ready rows t≠none)
  let r : Fin (Observed pages tapes shared ends).retained.length :=
    ⟨0,mark_positive pages tapes shared ends rows⟩
  have qLower : 16≤q := by
    have number : 0<Fintype.card I.Rows := Fintype.card_pos_iff.mpr ⟨I.privateRank r⟩
    exact Nat.mul_le_mul_left 16 number
  have mLower : 7*m≤8*(m-d) := by change 8*d≤m at room; omega
  have pay : (q-1)*(m-d)*b≤q*wins.card :=
    printed_success pages tapes shared ends I ready rows high pivot «public» (by
      intro i j
      by_cases eq : i=j
      · simpa only [if_pos eq] using identity i j
      · simpa only [if_neg eq] using identity i j)
  have allEq : all=m*b := by
    change Fintype.card (KalaiExactCoin.Word (Nat.clog 2 (8*pages)) × I.SolverBits)=m*b
    rw [Fintype.card_prod,KalaiExactCoin.word_card]
    rfl
  have exact : 105*all≤128*wins.card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<q)
    calc
      q*(105*all) = (15*q)*(7*m)*b := by rw [allEq]; ring
      _ ≤ (16*(q-1))*(8*(m-d))*b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) mLower)
      _ = 128*((q-1)*(m-d)*b) := by ring
      _ ≤ 128*(q*wins.card) := Nat.mul_le_mul_left _ pay
      _ = _ := by ring
  have rawPos : 0<all := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨(KalaiExactCoin.binaryDecode _).symm ⟨0,by positivity⟩,?_⟩
    exact ((fun _ _=>0,fun _ _=>0),(fun _ _=>0,fun _ _=>0))
  rw [PrivateVirtualUniform.prob_card]
  change (105/128:ℝ) ≤ (wins.card:ℝ)/(all:ℝ)
  apply (le_div_iff₀ (Nat.cast_pos.mpr rawPos)).mpr
  have priced : (105:ℝ)*(all:ℝ)≤128*(wins.card:ℝ) := by exact_mod_cast exact
  linarith only [priced]

end RetainedPrintedSolver
#print axioms RetainedPrintedSolver.success_fraction
