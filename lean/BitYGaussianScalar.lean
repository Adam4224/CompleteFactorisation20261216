module

public import BitYGaussianTrial

@[expose] public section

/-! A coefficient tries at most the supplied number of times, stopping
on the first accepted integer or on a short word. -/
namespace BitYGaussian
open BitXCode BitYCost BitYFeasible BitYMetadata BitYPre
open RoughDyadicCoefficientCursor
set_option maxRecDepth 22000
set_option maxHeartbeats 3700000
noncomputable section

abbrev Arg := ℕ × ℕ × List Bool
def params (σ j : ℕ) := T.pair (num σ) (num j)
def entry (x : Arg) := T.pair (params x.1 x.2.1) (.bits x.2.2)
def weight (x : Arg) := x.1.size+x.2.1

theorem uniform : Fast entry weight
    (fun x => packetScanTree integer (trialCursor x.1 x.2.1 x.2.2)) := by
  have a : Fast entry weight (fun x => .pair (.pair (num x.1) (num x.2.1)) (.bits x.2.2)) :=
    Fast.input
  have low : Small weight (fun x => x.2.1) := Small.scale.mono (fun _ => Nat.le_add_left _ _)
  exact trial ⟨Small.scale.mono (fun _ => Nat.le_add_right _ _),a.left.left⟩
    (Num.of_small low a.left.right) low a.right

def coin := BitYSeed.body uniform
def trialFee (σ j : ℕ) := (σ.size+j+2)^BitYSeed.exp uniform
def step := T.branch .arg (.literal .nil)
  (.branch (.fst (.fst .arg))
    (.app (.snd .outer) (.mk (.app predCode (.fst (.fst .outer))) (.snd (.fst .arg)))) .arg)
def scalar := T.branch (.fst .arg) (.mk (.mk (.literal .nil) (.snd .arg)) (.literal .nil))
  (.app (.lam step) (.app (.lam coin) (.mk .outer (.snd .arg))))
def context (σ j k : ℕ) (w : List Bool) :=
  T.pair (.pair (num k) (.bits w)) (.pair scalar (params σ j))
def per (σ j k : ℕ) := trialFee σ j+15*k.size+90
def scalarFee (σ j k : ℕ) := k*per σ j k+15

theorem scalar_count (σ j k : ℕ) (w : List Bool) :
    Within scalar (context σ j k w) (packetScanTree integer (scalarCursor σ j k w))
      (scalarFee σ j k) := by
  induction k generalizing w with
  | zero =>
    simp only [context,scalarCursor,num_zero,packetScanTree,packetAnswer,scalarFee,zero_mul]
    exact (Within.no Within.arg.left (.mk (.mk .literal Within.arg.right) .literal)).mono (by omega)
  | succ k ih =>
    let r := context σ j (k+1) w
    have idx : Within (.fst .arg) r (num (k+1)) 3 := Within.arg.left
    have env : Within .outer r (params σ j) 3 := Within.outer
    have call : Within (.app (.lam coin) (.mk .outer (.snd .arg))) r
        (packetScanTree integer (trialCursor σ j w)) (1+(3+3+1)+trialFee σ j+1) :=
      Within.app .lam (env.mk Within.arg.right) (BitYSeed.priced uniform (σ,j,w) _)
    have prev : k*per σ j k ≤ k*per σ j (k+1) := by
      have : k.size ≤ (k+1).size := Nat.size_le_size (Nat.le_succ k)
      exact Nat.mul_le_mul_left _ (by unfold per; omega)
    rw [scalarCursor,scalarFee,Nat.succ_mul]
    change Within scalar r _ _
    cases h : trialCursor σ j w with
    | none =>
      rw [h] at call
      exact (Within.positive idx (Nat.succ_pos _) (.app .lam call
        (.no .arg .literal))).mono (by unfold per; omega)
    | some pair =>
      obtain ⟨a,t⟩ := pair
      cases a with
      | some y =>
        rw [h] at call
        exact (Within.positive idx (Nat.succ_pos _) (.app .lam call
          (.yes .arg (.yes Within.arg.left.left .arg)))).mono (by unfold per; omega)
      | none =>
        rw [h] at call
        let s := T.pair (reply none t) (.pair step r)
        have old : Within .outer s r 3 := Within.outer
        have arg : Within .arg s (.pair (.pair .nil (.bits t)) .nil) 2 := Within.arg
        have dec := pred_visit old.left.left
        rw [Nat.add_sub_cancel] at dec
        have recurse := Within.app old.right (dec.mk arg.left.right) (ih t)
        unfold scalarFee at recurse
        exact (Within.positive idx (Nat.succ_pos _) (.app .lam call
          (.yes arg (.no arg.left.left recurse)))).mono (by unfold per at *; omega)

end
end BitYGaussian
#print axioms BitYGaussian.scalar_count
