module

public import DovetailEveryTape
public import Mathlib.Data.Nat.Factors

@[expose] public section

/-! Astra 6.2. An expected split cost uniform below the original
input gives a linear-in-bit-length overhead for complete recursive
factorisation. The returned divisor may be correlated with its price. -/
namespace RecursiveDovetailPrice
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound PrintedDovetailExecution
open VerifiedFactorTree

def weight (N : ℕ) := 2*N.primeFactorsList.length-1

theorem positive {N : ℕ} (h : 1<N) : 0<weight N := by
  have ne := (Nat.primeFactorsList_ne_nil N).mpr h
  have n:=List.length_pos_iff.mpr ne
  unfold weight;omega

theorem splits {N : ℕ} (d : Factor N) : weight N=weight d.val+weight (N/d.val)+1 := by
  have large:=d.property.1
  have divlarge:=(child_bounds d.property).1
  have prod:=Nat.mul_div_cancel' d.property.2.2
  have perm:=Nat.perm_primeFactorsList_mul (by omega : d.val≠0) (by omega : N/d.val≠0)
  rw [prod] at perm
  have eq := perm.length_eq
  rw [List.length_append] at eq
  have l:=positive large
  have r:=positive divlarge
  unfold weight at *
  omega

abbrev Answer := Option Tree × ℕ
abbrev Splitter := (N : ℕ) → Reader (Return N)

def children (left right : Reader Answer) (spent : ℕ) : Reader Answer :=
  left.bind fun a => right.bind fun b =>
    .done ((do return VerifiedFactorTree.Tree.node (←a.1) (←b.1)), spent+a.2+b.2)

def execute (split : Splitter) (gate : ℕ→ℕ) : ℕ→ℕ→Reader Answer
  | 0,N => .done ((if NativeLiteralPrimeTest.test N then some (.leaf N) else none),gate N)
  | n+1,N =>
    if NativeLiteralPrimeTest.test N then .done (some (.leaf N),gate N) else
      (split N).bind fun s=>match s.1 with
      | none=>.done (none,gate N+s.2)
      | some d=>children (execute split gate n d.val) (execute split gate n (N/d.val)) (gate N+s.2)

def time (x : Answer) : ℝ := x.2

theorem childPrice (l r : Reader Answer) (t : ℕ) :
    (children l r t).mean time=(t:ℝ)+l.mean time+r.mean time := by
  simp only [children,mean_bind,mean,time,Nat.cast_add]
  simp_rw [mean_add,mean_const]
  rfl

theorem expected (split : Splitter) (gate : ℕ→ℕ) (original : ℕ) {B : ℝ} (positiveB : 0≤B)
    (one : ∀N,1<N → N≤original → (gate N:ℝ)+(split N).mean cost≤B)
    (fuel N : ℕ) (lo : 1<N) (hi : N≤original) :
    (execute split gate fuel N).mean time≤(weight N:ℝ)*B := by
  have workNN (n : ℕ) : 0≤(split n).mean cost := by
    rw [←mean_const (split n) 0]
    exact mean_mono _ (fun x=>Nat.cast_nonneg x.2)
  have leaf (n : ℕ) (low : 1<n) (high : n≤original) : (gate n:ℝ)≤(weight n:ℝ)*B := by
    have bound:=one n low high
    have w : (1:ℝ)≤weight n := by exact_mod_cast positive low
    linarith only [bound,workNN n,mul_le_mul_of_nonneg_right w positiveB]
  induction fuel generalizing N with
  | zero => exact leaf N lo hi
  | succ t ih =>
    rw [execute]
    split
    · exact leaf N lo hi
    · rw [mean_bind]
      have eq (s : Return N) :
          (match s.1 with
           | none=>Reader.done (none,gate N+s.2)
           | some d=>children (execute split gate t d.val) (execute split gate t (N/d.val)) (gate N+s.2)).mean time
          ≤ ((gate N:ℝ)+cost s)+((weight N:ℝ)-1)*B := by
        cases s.1 with
        | none =>
          have w : (1:ℝ)≤weight N := by exact_mod_cast positive lo
          simp only [mean,time,cost,Nat.cast_add]
          linarith only [mul_nonneg (sub_nonneg.mpr w) positiveB]
        | some d =>
          have divlarge:=(child_bounds d.property).1
          have bounds:=splits d
          have lc:=ih _ d.property.1 (d.property.2.1.le.trans hi)
          have rc:=ih _ divlarge ((Nat.div_le_self _ _).trans hi)
          rw [childPrice,bounds]
          simp only [Nat.cast_add,Nat.cast_one,cost]
          calc
            _ ≤ ((gate N:ℝ)+(s.2:ℝ)+(weight d.val:ℝ)*B)+(weight (N/d.val):ℝ)*B := add_le_add (add_le_add_right lc _) rc
            _ = _ := by ring
      apply (mean_mono (split N) eq).trans
      rw [mean_add,mean_add,mean_const,mean_const]
      nlinarith only [one N lo hi]

theorem weight_bits (N : ℕ) (nz : N≠0) : weight N≤2*N.size := by
  have len (as : List ℕ) (ok : ∀x∈as,2≤x) : 2^as.length≤as.prod := by
    induction as with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (ok x (List.mem_cons_self ..)) (ih (fun y hy=>ok y (List.mem_cons_of_mem _ hy)))
  have h:=len N.primeFactorsList (fun _ hm=>(Nat.prime_of_mem_primeFactorsList hm).two_le)
  rw [Nat.prod_primeFactorsList nz] at h
  have less:=Nat.lt_size.mpr h
  unfold weight
  omega

theorem full_price (split : Splitter) (gate : ℕ→ℕ) {N : ℕ} (large : 1<N) {B : ℝ}
    (pos : 0≤B) (local_price : ∀d,1<d → d≤N → (gate d:ℝ)+(split d).mean cost≤B) :
    (execute split gate N.size N).mean time≤(2*N.size:ℝ)*B := by
  apply (expected split gate N pos local_price N.size N large le_rfl).trans
  apply mul_le_mul_of_nonneg_right _ pos
  exact_mod_cast weight_bits N (by omega)


end RecursiveDovetailPrice
set_option linter.hashCommand false in
#print axioms RecursiveDovetailPrice.expected
