module

public import BitYScreenPack
import all BitYPrivateGateRun

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open FastEllipticMergedReport (positive)
open LatePrivateReports (neutral stamp)
open private prepared_combined from BitYPrivateGateRun
open BitScreenArithmeticCutoffs (baseCutoff target)
open FastEllipticMergedReport (mergeTree residualDvd residualPositive)

def Nice (r : Report N i a) : Prop :=
  Cheap r.base ∧ nodes r.base = 1 ∧ Cheap r.fast ∧ nodes r.fast ≤ 3*a.size+potential a+2

theorem cheap_merged (base : ℕ) (p : Tree a) {q : Tree (extract base p).2}
    (good : ReachedTree q) :
    Cheap (mergeTree base p q) ∧ nodes (mergeTree base p q) ≤ 3*a.size+potential a+2 := by
  have pack := cheap_pack (SmallPart.extractSound base p).1
  have fast : Cheap q := fun h => extract_price_le good h
  have h := cheap_join pack.1 fast
  have l := (extract_size base p).1
  have count := (reached_nodes good).trans (potential_mono
    (Nat.le_of_dvd (positive p) (residualDvd base p)))
  unfold mergeTree
  rw [cheap_cast,nodes_cast]
  exact ⟨h.1,by omega⟩

theorem stamped {t : Tree a} (pos : 0<a)
    (good : Cheap t ∧ nodes t ≤ 3*a.size+potential a+2) : Nice (stamp N i pos t) := by
  have base : ReachedTree (neutral a pos) ∧ nodes (neutral a pos) = 1 := by
    unfold neutral
    split
    · rename_i e; subst a; exact ⟨by trivial,rfl⟩
    · exact ⟨by trivial,rfl⟩
  refine ⟨fun h => extract_price_le base.1 h,base.2,?_⟩
  simp only [stamp,cheap_cast,nodes_cast]
  exact good

theorem gate_shape (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<a) (fit : a≤N)
    {bits tail : List Bool} {r : Report N i a}
    (h : BitPrivatePaidScreen.gate rh grh k N i a pos bits=some (r,tail)) : Nice r := by
  let s : CutoffArgs := ⟨k,N,i⟩
  let base := baseCutoff k N i
  let y := target N i
  rw [paid_gate_source rh grh s,prepared_combined rh grh i pos fit] at h
  change gateCombined rh grh N base y N.size i pos (genusPrefix rh grh base N.size N pos bits)=_ at h
  cases hg : genusPrefix rh grh base N.size N pos bits with
  | none => rw [hg] at h; contradiction
  | some z =>
    obtain ⟨p,rest⟩ := z
    rw [hg,gateCombined] at h
    cases he : fastTail rh grh N y N.size base p rest with
    | none => rw [he] at h; contradiction
    | some z =>
      obtain ⟨q,w⟩ := z
      rw [he,Option.map_some] at h
      have eq := congrArg Prod.fst (Option.some.inj h)
      change stamp N i pos (mergeTree base p q)=r at eq
      rw [←eq]
      apply stamped
      exact cheap_merged base p (fast_reached rh grh NativeLiteralPrimeTest.test N.size y N.size N
        _ (residualPositive base p) rest q w he)
end BitYScreen
#print axioms BitYScreen.gate_shape
