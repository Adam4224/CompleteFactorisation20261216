module

public import BitTapeSmallDivisor
public import BitYPreDivisor

@[expose] public section

/-! Search in the literal preparer's ascending order. One local call
handles one candidate and discards its workspace before the next. -/
noncomputable section
namespace BitTape.Private.Genus.Divide
open BitXCode (T num predCode succCode)
open BitYCost (Call Within)
open BitYPre (divTestCost pred_visit succ_apply proper_counted reportedTree)
open TreeIO (width state)
open SmallFactorBranch (Divisor)
open GuardedCantorArithmetic (proper)

local instance (a d : ℕ) : Decidable (proper a d) :=
  inferInstanceAs (Decidable (1<d ∧ d<a ∧ d∣a))

def search (a d l : ℕ) : Option (Divisor a) :=
  (List.range' d l).findSome? (fun j=>if h : proper a j then some ⟨j,h⟩ else none)

theorem search_eq (a z : ℕ) : search a 0 (min a (z+1))=SmallFactorPreparation.trialDivisor a z := by
  rw [search,SmallFactorPreparation.trialDivisor,List.range_eq_range']

def source (a d l : ℕ) := T.pair (num a) (.pair (num d) (num l))

noncomputable def body : T :=
  let a := T.fst .arg
  let d := T.fst (.snd .arg)
  let l := T.snd (.snd .arg)
  let result := T.mk (.mk d (.literal .nil)) (.literal .nil)
  let next := T.mk (.mk a (.mk (.app succCode d) (.app predCode l))) (.literal (.bit true))
  let check := T.app (.app YPrograms.code.SmallFactorPreparation.properDec a) d
  .branch l (.literal (.pair .nil .nil)) (.branch check next result)

noncomputable def code := T.pair body .nil

def unit (B : ℕ) := divTestCost B+30*B+200

def room (B : ℕ) := 60*B+20+unit B

noncomputable def block := TreeIO.loop code

theorem source_width {a d l B : ℕ} (ha : a.size≤B) (hd : d.size≤B) (hl : l.size≤B) :
    width (source a d l)≤12*B+5 := by
  have x := BitTape.Genus.width_num a
  have y := BitTape.Genus.width_num d
  have z := BitTape.Genus.width_num l
  simp only [source,TreeIO.pair_width]
  omega

theorem path {a d l A : ℕ} (cap : a≤A) (bound : d+l≤A) :
    TreeIO.Path code (room A.size) (source a d l) (reportedTree (search a d l)) (l+1) := by
  have wa := Nat.size_le_size cap
  induction l generalizing d with
  | zero =>
    have old := source_width wa (Nat.size_le_size (show d≤A by omega)) (Nat.size_le_size (Nat.zero_le A))
    have h : Call code (source a d 0) (.pair .nil (.bit false)) 6 := by
      apply Call.body
      have r : Within (.snd (.snd .arg)) (TreeIO.frame body (source a d 0) .nil) (num 0) 4 := Within.arg.right.right
      rw [BitXCode.num_zero] at r
      exact Within.no r Within.literal
    have fee : width (source a d 0)+width T.nil+6 ≤ room A.size := by
      unfold room; rw [TreeIO.nil_width]; omega
    exact TreeIO.Path.last h fee (by decide)
  | succ l ih =>
    have wd := Nat.size_le_size (show d≤A by omega)
    have wl := Nat.size_le_size (show l+1≤A by omega)
    have old := source_width wa wd wl
    let e := TreeIO.frame body (source a d (l+1)) .nil
    have arg : Within .arg e (source a d (l+1)) 2 := Within.arg
    have n := arg.left
    have j := arg.right.left
    have l' := arg.right.right
    have p := proper_counted n j wa wd
    by_cases hit : proper a d
    · rw [decide_eq_true hit] at p
      have c : Call code (source a d (l+1)) (.pair (reportedTree (n:=a) (some ⟨d,hit⟩)) (.bit false)) (unit A.size) := by
        apply Call.body
        exact (Within.positive l' (Nat.succ_pos l) (p.yes (j.mk Within.literal |>.mk Within.literal))).mono
          (by unfold unit; omega)
      have s : search a d (l+1)=some ⟨d,hit⟩ := by
        rw [search,List.range'_succ,List.findSome?_cons,dite_eq_left hit]
      rw [s]
      have w := BitTape.Genus.width_result (n:=a) (some ⟨d,hit⟩)
      exact TreeIO.Path.last c (by unfold room; omega) (by omega)
    · rw [decide_eq_false hit] at p
      have prev := pred_visit l'
      rw [Nat.add_sub_cancel] at prev
      have c : Call code (source a d (l+1)) (.pair (source a (d+1) l) (.bit true)) (unit A.size) := by
        apply Call.body
        exact (Within.positive l' (Nat.succ_pos l) (p.no (n.mk ((succ_apply j).mk prev) |>.mk Within.literal))).mono
          (by unfold unit; omega)
      have s : search a d (l+1)=search a (d+1) l := by
        simp only [search,List.range'_succ,List.findSome?_cons,dite_eq_right hit]
      rw [s]
      have new := source_width wa (Nat.size_le_size (show d+1≤A by omega)) (Nat.size_le_size (show l≤A by omega))
      exact TreeIO.Path.next c (by unfold room; omega) (ih (d:=d+1) (by omega))

def price (a z : ℕ) := (z+2)*TreeIO.fee code (room a.size)+1

theorem exec (a z : ℕ) : block.Exec (state (source a 0 (min a (z+1))) true)
    (state (reportedTree (SmallFactorPreparation.trialDivisor a z)) false) (price a z) := by
  rw [←search_eq]
  exact (TreeIO.pay (path (A:=a) le_rfl (by simpa only [Nat.zero_add] using min_le_left a (z+1)))).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by have := min_le_right a (z+1); omega)) _)

end BitTape.Private.Genus.Divide
#print axioms BitTape.Private.Genus.Divide.exec
