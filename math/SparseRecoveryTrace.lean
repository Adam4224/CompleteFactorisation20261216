module

public import SparseRecoveryEuclid

@[expose] public section

/-! Astra 6.2. Charge true leading-degree divisions along the exact
executable stopped Euclid branch. Stored array or word length cannot
turn the telescoping quotient charge into cubic work. -/
namespace SparseRecoveryTrace
open Polynomial SparseSolverField SparseRecoveryCodec SparseRecoveryDivision SparseRecoveryEuclid
open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open scoped Polynomial
set_option maxHeartbeats 3000000

def shifts {k : ℕ} (f : Word) (m : ℕ) : ℕ→Row k→Row k→List ℕ
  | 0,_,_ => []
  | fuel+1,x,y =>
    let dy := SparseRecoveryCodec.natDegree y.rem
    if dy<m then [] else
      steps x.rem dy::shifts f m fuel y (update f x y)

variable {k : ℕ} (s : Seed k)

theorem steps_native {a b : PolyTape k} (bne : interpret s b≠0)
    (descends : (interpret s b).degree<(interpret s a).degree) :
    steps a (SparseRecoveryCodec.natDegree b)=
      (interpret s a / interpret s b).natDegree+1 := by
  have ane : interpret s a≠0 := by
    intro e
    rw [e,degree_zero] at descends
    exact (not_lt_of_ge bot_le) descends
  have qne : interpret s a / interpret s b≠0 :=
    fun h=>(not_lt_of_gt descends) ((Polynomial.div_eq_zero_iff bne).mp h)
  have deg := degree_add_div bne (le_of_lt descends)
  rw [degree_eq_natDegree bne,degree_eq_natDegree ane,degree_eq_natDegree qne] at deg
  have eq : (interpret s b).natDegree+(interpret s a / interpret s b).natDegree=(interpret s a).natDegree := by
    exact_mod_cast deg
  have someDegree : degree? a=some (interpret s a).natDegree := by
    have h := degree_value s a
    rw [degree_eq_natDegree ane] at h
    exact h
  rw [steps,someDegree,natDegree_value s b]
  change (interpret s a).natDegree+1-(interpret s b).natDegree=_
  omega

theorem literal_quotient_width {a b : PolyTape k} (bne : interpret s b≠0)
    (descends : (interpret s b).degree<(interpret s a).degree) :
    (divide (seedWord s) a b).1.length=(interpret s a / interpret s b).natDegree+1 := by
  have someDegree : degree? b=some (interpret s b).natDegree := by
    have h := degree_value s b
    rw [degree_eq_natDegree bne] at h
    exact h
  rw [divide,someDegree,quotient_length]
  rw [←natDegree_value s b]
  exact steps_native s bne descends

theorem shifts_eq (pos : 0<k) (m fuel : ℕ) (mp : 0<m) (x y : Row k)
    (order : (interpret s y.rem).degree<(interpret s x.rem).degree) :
    shifts (seedWord s) m fuel x y =
      SparseForwardEuclid.quotientCharges m fuel (interpretRow s x) (interpretRow s y) := by
  induction fuel generalizing x y with
  | zero => rfl
  | succ fuel ih =>
    have obs := natDegree_value s y.rem
    by_cases stop : SparseRecoveryCodec.natDegree y.rem<m
    · have realStop : (interpretRow s y).rem.natDegree<m := obs ▸ stop
      simp only [shifts,if_pos stop,SparseForwardEuclid.quotientCharges,if_pos realStop]
    · have realStop : ¬(interpretRow s y).rem.natDegree<m := obs ▸ stop
      have bne : interpret s y.rem≠0 := by
        intro z
        rw [z,natDegree_zero] at obs
        omega
      have next : (interpret s (update (seedWord s) x y).rem).degree<
          (interpret s y.rem).degree := by
        have h := congrArg SparseForwardEuclid.Row.rem (interpret_update s pos x y)
        have eq : interpret s (update (seedWord s) x y).rem =
            interpret s x.rem % interpret s y.rem := h
        rw [eq]
        exact EuclideanDomain.mod_lt _ bne
      rw [shifts,if_neg stop,SparseForwardEuclid.quotientCharges,if_neg realStop,
        ih y (update (seedWord s) x y) next,interpret_update s pos,steps_native s bne order]
      rfl

theorem actual_charge (pos : 0<k) (m : ℕ) (mp : 0<m) (reads : List (Code k))
    (len : reads.length=2*m) :
    (shifts (seedWord s) m (2*m) (first k m) (second reads.reverse)).sum≤2*m := by
  have a := interpret_first s pos m
  have b := (interpret_second s pos reads.reverse).trans
    (congrArg SparseForwardEuclid.init₁ (reversed_reads s m mp reads len))
  have deg := SparseScalarTranscript.degree_reversed m mp (fun i=>(reads.map s.codec).getD i 0)
  have strict : (interpret s (second reads.reverse).rem).degree<(interpret s (first k m).rem).degree := by
    change (interpretRow s (second reads.reverse)).rem.degree<
      (interpretRow s (first k m)).rem.degree
    rw [a,b]
    let Z := SparseScalarTranscript.reversed m (fun i=>(reads.map s.codec).getD i 0)
    change Z.degree<(X^(2*m):s.Scalar[X]).degree
    rw [degree_X_pow]
    have cap : Z.natDegree<2*m := deg
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr cap)
  rw [shifts_eq s pos m _ mp _ _ strict,a,b]
  exact SparseForwardEuclid.search_charges m _ mp deg

end SparseRecoveryTrace
#print axioms SparseRecoveryTrace.literal_quotient_width
#print axioms SparseRecoveryTrace.actual_charge
