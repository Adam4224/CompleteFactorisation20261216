module

public import BitYScreenThreshold
import all BitYPrivateExtractPrice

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
open BitPrivateBandTest (member distinct)
open BitYPre (eq_apply succ_apply)
open SmallPart (value)
open private factor_dvd from BitYPrivateExtractPrice

def Narrow (w : ℕ) (fs : Factors) := ∀ z∈fs, z.1.size ≤ w

theorem factors_width (s : State a) : Narrow a.size s.factors := by
  intro z h
  have m := dvd_pow_self z.1 (s.valid z h).2.ne'
  have d := m.trans (factor_dvd h)
  have y := d.trans (show value s.factors ∣ a from ⟨s.remaining,s.product.symm⟩)
  exact Nat.size_le_size (Nat.le_of_dvd (limits s).1 y)

def appears : T :=
  .branch .arg (.literal .nil)
    (.branch ((eqCode.app .outer).app T.arg.fst.fst) (T.self.app T.arg.snd) (.literal (.bit true)))

theorem appears_run (fs : Factors) (hp : a.size≤w) :
    Within appears (.pair (factorsTree fs) (.pair appears (num a)))
      (.bit (decide (a ∈ fs.map Prod.fst))) (fs.length*(76*w+150)+10) := by
  induction fs with
  | nil => exact (Within.arg.no .literal).mono (by rw [List.length_nil,zero_mul]; decide)
  | cons z zs ih =>
    let e := T.pair (factorsTree (z::zs)) (.pair appears (num a))
    have arg : Within T.arg e (factorsTree (z::zs)) 2 := .arg
    have q := eq_apply (show Within T.outer e (num a) 3 from .outer)
      (show Within T.arg.fst.fst e (num z.1) 4 from arg.left.left)
    rw [List.length_cons,Nat.succ_mul,List.map_cons]
    by_cases h : a=z.1
    · rw [decide_eq_true h] at q
      rw [decide_eq_true (List.mem_cons.mpr (Or.inl h))]
      exact (arg.yes (q.yes .literal)).mono (by omega)
    · rw [decide_eq_false h] at q
      rw [show decide (a ∈ z.1 :: zs.map Prod.fst) = decide (a ∈ zs.map Prod.fst) by apply decide_eq_decide.mpr; simp [h]]
      exact (arg.yes (q.no (Within.app Within.self arg.right ih))).mono (by omega)

def tally (N : ℕ) (i : Fin 5) (fs : Factors) :=
  ((fs.map Prod.fst).toFinset.filter (fun p => member N i p=true)).card

theorem tally_le (N : ℕ) (i : Fin 5) (fs : Factors) : tally N i fs ≤ fs.length := by
  refine (Finset.card_filter_le _ _).trans ?_
  simpa only [List.length_map] using (List.toFinset_card_le (l:=fs.map Prod.fst))

theorem tally_step (N : ℕ) (i : Fin 5) (z : ℕ × ℕ) (zs : Factors) :
    tally N i (z::zs) =
      if z.1 ∈ zs.map Prod.fst then tally N i zs
      else if member N i z.1 then tally N i zs+1 else tally N i zs := by
  unfold tally
  rw [List.map_cons,List.toFinset_cons]
  by_cases h : z.1 ∈ zs.map Prod.fst
  · rw [ite_eq_left h,Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)]
  · have notin : z.1 ∉ (zs.map Prod.fst).toFinset := by simpa using h
    rw [ite_eq_right h,Finset.filter_insert]
    split
    · exact Finset.card_insert_of_notMem (by simp [notin])
    · rfl
end BitYScreen
#print axioms BitYScreen.tally_step
