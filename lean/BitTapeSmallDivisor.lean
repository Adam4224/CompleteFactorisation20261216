module

public import BitTapeGenusWord

@[expose] public section

/-! Bounded descending proper-divisor search. One fixed local tree
routine computes every round, including checking both strict inequalities
and advancing the binary candidate. Its only live words are n and d. -/
noncomputable section
namespace BitTape.SmallDivisor
open BitXCode (T num predCode ltCode eqCode modCode)
open BitYCost (Within Call)
open BitYPre
open GuardedCantorArithmetic (proper)
open SmallFactorBranch (Divisor)
open TreeIO (width)
open BitYFeasible (Small)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def search (n : ℕ) : ℕ → Option (Divisor n)
  | 0 => none
  | d+1 => if h : proper n (d+1) then some ⟨d+1,h⟩ else search n d

theorem complete {N z d : ℕ} (lim : d≤z) (ok : proper N d) :
    ∃ e, search N z=some e ∧ d≤e.val := by
  induction z with
  | zero => have := ok.1; omega
  | succ z ih =>
    rw [search]
    split
    · exact ⟨_,rfl,lim⟩
    · apply ih
      by_cases e : d=z+1
      · subst d; contradiction
      · omega

theorem upper {N z : ℕ} {e : Divisor N} (h : search N z=some e) : e.val≤z := by
  induction z with
  | zero => cases h
  | succ z ih =>
    rw [search] at h
    split at h
    · cases h; exact le_rfl
    · exact Nat.le_succ_of_le (ih h)

theorem none_iff {N z : ℕ} : search N z=none ↔ ∀ d≤z, ¬proper N d := by
  constructor
  · intro e d le h
    obtain ⟨a,f,_⟩ := complete le h
    rw [e] at f
    contradiction
  · intro h
    cases e : search N z with
    | none => rfl
    | some d => exact (h _ (upper e) d.property).elim

def input (n d : ℕ) := T.pair (num n) (num d)
def test : T :=
  let n := T.fst .arg
  let d := T.snd .arg
  let a := T.app (.app ltCode (.literal (num 1))) d
  let b := T.app (.app ltCode d) n
  let c := T.app (.app eqCode (.app (.app modCode n) d)) (.literal (num 0))
  andTest a (andTest b c)

def step : T :=
  let n := T.fst .arg
  let d := T.snd .arg
  let resume := T.mk (.mk n (.app predCode d)) (.literal (.bit true))
  let finish := T.mk (.mk d (.literal .nil)) (.literal (.bit false))
  .branch d (.literal (.pair .nil (.bit false))) (.branch test resume finish)

def code := T.pair step .nil

def roundPrice (n z : ℕ) := reportCost n+15*z.size+100
def room (n z : ℕ) := 8*(n.size+z.size)+10+roundPrice n z
def unit (n z : ℕ) := TreeIO.fee code (room n z)+1
def block : Block Pair.Port := TreeIO.loop code

theorem test_call (n d : ℕ) :
    Within test (.pair (input n d) code) (.bit (decide (proper n d))) (reportCost n) := by
  let env := T.pair (input n d) code
  have nc : Within (.fst .arg) env (num n) 3 := Within.arg.left
  have dc : Within (.snd .arg) env (num d) 3 := Within.arg.right
  have l := lt_apply (Within.literal (y:=num 1)) dc
  have u := lt_apply dc nc
  have m := eq_apply (mod_apply nc dc) (Within.literal (y:=num 0))
  have all := and_test_counted l (and_test_counted u m)
  have e : (decide (1<d) && (decide (d<n) && decide (n%d=0))) = decide (proper n d) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,proper,Nat.dvd_iff_mod_eq_zero]
  rw [e] at all
  have w₁ : min (1:ℕ).size d.size≤1 := (min_le_left _ _).trans (by decide)
  have w₂ := min_le_right d.size n.size
  have w₃ : min (n%d).size (0:ℕ).size≤0 := (min_le_right _ _).trans (by decide)
  have fee : BitYArithmetic.divCost n d ≤ n.size*(159*n.size+192) := by
    unfold BitYArithmetic.divCost
    gcongr
    exact min_le_left _ _
  apply all.mono
  unfold reportCost
  omega

theorem input_width (n z d : ℕ) (lim : d≤z) :
    width (input n d) ≤ 4*(n.size+z.size)+3 := by
  have := Genus.width_num n
  have := Genus.width_num d
  have := Nat.size_le_size lim
  rw [input,TreeIO.pair_width]
  omega

theorem path (n z d : ℕ) (lim : d≤z) :
    TreeIO.Path code (room n z) (input n d) (reportedTree (search n d)) (d+1) := by
  induction d with
  | zero =>
    have dc : Within (.snd .arg) (.pair (input n 0) code) (num 0) 3 := Within.arg.right
    rw [BitXCode.num_zero] at dc
    have c : Call code (input n 0) (.pair .nil (.bit false)) 5 :=
      ⟨step,.nil,rfl,Within.no dc Within.literal⟩
    refine TreeIO.Path.last c ?_ (Nat.succ_pos _)
    have := input_width n z 0 lim
    rw [show reportedTree (search n 0)=.nil from rfl,TreeIO.nil_width]
    unfold room roundPrice
    omega
  | succ d ih =>
    let env := T.pair (input n (d+1)) code
    have nc : Within (.fst .arg) env (num n) 3 := Within.arg.left
    have dc : Within (.snd .arg) env (num (d+1)) 3 := Within.arg.right
    have check := test_call n (d+1)
    have size := input_width n z _ lim
    rw [search]
    split
    case isTrue ok =>
      rw [decide_eq_true ok] at check
      have c : Call code (input n (d+1)) (.pair (reportedTree (n:=n) (some ⟨d+1,ok⟩)) (.bit false))
          (roundPrice n z) := by
        refine ⟨step,.nil,rfl,?_⟩
        exact (Within.positive dc (Nat.succ_pos _) (Within.yes check
          (Within.mk (Within.mk dc Within.literal) Within.literal))).mono (by unfold roundPrice;omega)
      refine TreeIO.Path.last c ?_ (Nat.succ_pos _)
      have := Genus.width_result (n:=n) (some ⟨d+1,ok⟩)
      unfold room
      omega
    case isFalse no =>
      rw [decide_eq_false no] at check
      have prev := pred_visit dc
      rw [Nat.add_sub_cancel] at prev
      have bound := Nat.size_le_size lim
      have c : Call code (input n (d+1)) (.pair (input n d) (.bit true)) (roundPrice n z) := by
        refine ⟨step,.nil,rfl,?_⟩
        exact (Within.positive dc (Nat.succ_pos _) (Within.no check
          (Within.mk (Within.mk nc prev) Within.literal))).mono (by unfold roundPrice;omega)
      refine TreeIO.Path.next c ?_ (ih (by omega))
      have := input_width n z d (by omega)
      unfold room
      omega

theorem exec (N z : ℕ) :
    block.Exec (TreeIO.state (.pair (num N) (num z)) true)
      (TreeIO.state (reportedTree (search N z)) false) ((z+1)*unit N z) := by
  apply (TreeIO.pay (path N z z le_rfl)).mono
  unfold unit
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem polynomial {S : Type} {u n z : S → ℕ} (hn : Small u (fun s => (n s).size))
    (hz : Small u (fun s => (z s).size)) : Small u (fun s => unit (n s) (z s)) := by
  have r := ((report_small_fee hn).add ((Small.const 15).mul hz)).add (.const 100)
  have w := (((Small.const 8).mul (hn.add hz)).add (.const 10)).add r
  exact ((w.add (.const 2)).pow (TreeIO.each code).choose).add (.const 1)

end BitTape.SmallDivisor
#print axioms BitTape.SmallDivisor.exec
#print axioms BitTape.SmallDivisor.complete
#print axioms BitTape.SmallDivisor.polynomial
