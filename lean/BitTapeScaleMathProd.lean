module

public import BitTapeScaleMath

@[expose] public section

/-! A multiplication mask is an executable function of the field word and
the scalar. Its correctness uses the same literal quotient-field codec as
the sparse solver. -/
namespace BitTape.ScaleMath
open SparseBitPolynomial (Word)
open SparseRecoveryCodec (Code codec_add codec_zero)
open SparseSolverField (Seed)
open SparseBitField (seedWord multiply_correct)
open SparseSequentialBits (prod scaleTape Tape)
open BitTape.Sparse (encode length_encode payloads)
variable {k : ℕ}

private theorem coefficient (z a b : ZMod 2) :
    Bool.xor (decide (z ≠ 0)) (decide (a ≠ 0) && decide (b ≠ 0)) = decide (z+a*b ≠ 0) := by
  revert z a b
  decide

theorem dot_aux (a x : Code k) (z : ZMod 2) :
    (List.zipWith (· && ·) (encode a) (encode x)).foldl Bool.xor (decide (z≠0)) =
      decide (z + ∑ i, a i * x i ≠ 0) := by
  induction k generalizing z with
  | zero => simp [encode]
  | succ k ih =>
    rw [Fin.sum_univ_succ,←add_assoc]
    unfold encode
    rw [List.ofFn_succ,List.ofFn_succ (f:=fun i=>decide (x i ≠ 0)),
      List.zipWith_cons_cons,List.foldl_cons,coefficient]
    exact ih (fun i=>a i.succ) (fun i=>x i.succ) _

theorem dot_encode (a x : Code k) :
    dot (encode a) (encode x) = decide ((∑ i, a i * x i) ≠ 0) := by
  simpa only [zero_add, dot, ne_eq, not_true_eq_false, decide_false] using dot_aux a x 0

private theorem component (a b : ZMod 2) : (if b = 0 then 0 else a) = a*b := by
  revert a b
  decide

theorem decomposition (x : Code k) : (∑ j, if x j = 0 then 0 else unit j) = x := by
  funext i
  rw [Finset.sum_apply]
  simp only [ite_apply, Pi.zero_apply, component, unit, ite_mul, zero_mul, one_mul]
  simp

noncomputable def scalar (s : Seed k) (a : Code k) : Code k →+ Code k where
  toFun x := prod (seedWord s) a x
  map_zero' := by
    apply s.codec.injective
    rw [prod,multiply_correct,codec_zero,mul_zero]
  map_add' x y := by
    apply s.codec.injective
    rw [codec_add,prod,prod,prod,multiply_correct,multiply_correct,multiply_correct,codec_add,mul_add]

theorem matrix_prod (s : Seed k) (a x : Code k) (i : Fin k) :
    (∑ j, coefficients (seedWord s) a i j * x j) = prod (seedWord s) a x i := by
  change _ = scalar s a x i
  conv_rhs => rw [←decomposition x,map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [←component]
  split
  · rw [map_zero]; rfl
  · rfl

theorem applyMasks_prod (s : Seed k) (a x : Code k) :
    applyMasks (masks (seedWord s) a) (encode x) = encode (prod (seedWord s) a x) := by
  rw [applyMasks,masks,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i=>(dot_encode (coefficients (seedWord s) a i) x).trans
    (by rw [matrix_prod]))

def blocks (f : Word) (d : Tape k) := d.map (fun a => masks f a.2)

def applyBlocks (ms : List (List (List Bool))) (xs : List Row) :=
  List.zipWith (fun ms (x : Row) => (x.1,applyMasks ms x.2)) ms xs

theorem applyBlocks_scaleTape (s : Seed k) (d x : Tape k) :
    applyBlocks (blocks (seedWord s) d) (payloads encode x) =
      payloads encode (scaleTape (seedWord s) d x) := by
  unfold applyBlocks blocks payloads scaleTape
  induction d generalizing x with
  | nil => rfl
  | cons a d ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      simp only [List.map_cons,List.zipWith_cons_cons,ih,applyMasks_prod]

end BitTape.ScaleMath
#print axioms BitTape.ScaleMath.applyMasks_prod
#print axioms BitTape.ScaleMath.applyBlocks_scaleTape
