module

public import FairKalaiIndex
public import LiteralClassVector
public import SmallFactorBranch

@[expose] public section

/-! Astra 6.2. The genus-two branch takes exactly eight binary words per
trial at the current cofactor's width. Their joint law is uniform. -/
noncomputable section
namespace SmallFactorFairBlocks
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiExactCoin LiteralClassVector SmallFactorBranch GuardedCantorRecognition
open scoped BigOperators

def digit (k : ℕ) := mapped (FairKalaiIndex.word k) (binaryDecode k)

def vector (r : Reader α) : (n : ℕ)→Reader (Fin n→α)
  | 0=>.done Fin.elim0
  | n+1=>r.bind (fun x=>mapped (vector r n) (pack n x))

theorem depth_bind (r : Reader α) (f : α→Reader β) (b : ℕ) (fit : ∀x,(f x).depth≤b) :
    (r.bind f).depth≤r.depth+b := by
  induction r with
  | done a=>simpa only [Reader.bind,Reader.depth,Nat.zero_add] using fit a
  | draw l u ih iu=>
    simp only [Reader.bind,Reader.depth]
    omega

theorem depth_map (r : Reader α) (f : α→β) : (mapped r f).depth≤r.depth := by
  simpa only [Nat.add_zero] using! depth_bind r (fun x=>Reader.done (f x)) 0 (fun _=>le_refl 0)

theorem depth_word (k : ℕ) : (FairKalaiIndex.word k).depth≤k := by
  induction k with
  | zero=>exact le_refl _
  | succ k ih=>
    rw [FairKalaiIndex.word,Reader.depth]
    exact Nat.succ_le_succ (max_le ((depth_map _ _).trans ih) ((depth_map _ _).trans ih))

theorem depth_vector (r : Reader α) (n : ℕ) : (vector r n).depth≤n*r.depth := by
  induction n with
  | zero=>simp [vector,Reader.depth]
  | succ n ih=>
    rw [vector,Nat.succ_mul]
    exact (depth_bind r _ (n*r.depth) (fun x=>(depth_map _ (pack n x)).trans ih)).trans_eq (Nat.add_comm _ _)

theorem digit_mean (k : ℕ) (f : Fin (2^k)→ℝ) :
    (digit k).mean f=(∑ i,f i)/(Fintype.card (Fin (2^k)):ℝ) := by
  rw [digit,map_mean,FairKalaiIndex.word_mean,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact congrArg (·/(2:ℝ)^k) (Equiv.sum_comp (binaryDecode k) f)

theorem vector_mean [Fintype α] (r : Reader α)
    (price : ∀f : α→ℝ,r.mean f=(∑x,f x)/(Fintype.card α:ℝ)) (n : ℕ) (g : (Fin n→α)→ℝ) :
    (vector r n).mean g=(∑ t,g t)/(Fintype.card (Fin n→α):ℝ) := by
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  induction n with
  | zero=>
    rw [Finset.univ_unique,Finset.sum_singleton,pow_zero,div_one]
    exact congrArg g (Subsingleton.elim _ _)
  | succ n ih=>
    rw [vector,mean_bind,price]
    simp_rw [map_mean,ih]
    rw [←Finset.sum_div,div_div,pow_succ]
    congr 1
    have eq:=Equiv.sum_comp (separate n α).symm g
    rw [Fintype.sum_prod_type] at eq
    simpa only [separate,Equiv.coe_fn_symm_mk] using! eq

def block (a y L : ℕ) : Reader (Blocks a y L) :=
  vector (vector (digit a.size) 8) (SmallPart.trials (cutoffBits y) L)

theorem depth_block (a y L : ℕ) :
    (block a y L).depth≤SmallPart.trials (cutoffBits y) L*(8*a.size) :=
  (depth_vector _ _).trans (Nat.mul_le_mul_left _ ((depth_vector _ _).trans
    (Nat.mul_le_mul_left _ ((depth_map _ _).trans (depth_word _)))))

theorem block_mean (a y L : ℕ) (f : Blocks a y L→ℝ) :
    (block a y L).mean f=(∑x,f x)/(Fintype.card (Blocks a y L):ℝ) :=
  vector_mean _ (vector_mean _ (digit_mean _) 8) _ f

end SmallFactorFairBlocks
set_option linter.hashCommand false in
#print axioms SmallFactorFairBlocks.block_mean
