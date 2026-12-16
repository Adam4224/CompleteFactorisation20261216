module

public import SparseSequentialEvaluation

@[expose] public section

/-! Astra 6.2. Indexed coefficient widths along the executable sparse
recovery loop. The existing true-degree trace counts the actual quotient
positions. Each coefficient row grows by at most that many places. -/
namespace BitSparseRecovery
open Polynomial SparseSolverField SparseRecoveryCodec SparseRecoveryDivision SparseRecoveryEuclid
open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open SparseRecoveryTrace (shifts steps_native literal_quotient_width actual_charge)
open scoped Polynomial
set_option maxHeartbeats 6500000

theorem plus_length {k : ℕ} (a b : PolyTape k) :
    (plus a b).length=max a.length b.length := by
  induction a generalizing b with
  | nil=>simp [plus]
  | cons x a ih=>
    cases b with
    | nil=>simp [plus]
    | cons y b=>
      simp only [plus,List.length_cons,ih]
      omega

theorem scale_length {k : ℕ} (f : Word) (x : Code k) (a : PolyTape k) :
    (scale f x a).length=a.length := List.length_map _

theorem times_length {k : ℕ} (f : Word) (a b : PolyTape k) :
    (times f a b).length≤a.length+b.length := by
  induction a with
  | nil=>simp [times]
  | cons x a ih=>
    simp only [times,plus_length,scale_length,List.length_cons]
    exact max_le (by omega) (by omega)

theorem trim_le {k : ℕ} (a : PolyTape k) : (trim a).length≤a.length := by
  cases h : degree? a with
  | none=>simp [trim,h]
  | some d=>simp only [trim,h,List.length_take]; exact Nat.min_le_right _ _

theorem loop_rem_le {k : ℕ} (f : Word) (d : ℕ) (b : PolyTape k) (inv : Code k)
    (n : ℕ) (a : PolyTape k) : (loop f d b inv n a).2.length≤d := by
  induction n generalizing a with
  | zero=>simp only [loop,List.length_take]; exact Nat.min_le_left _ _
  | succ n ih=>exact ih (eliminate f d n b inv a).2

variable {k : ℕ} (s : Seed k)

theorem divide_rem_le (a b : PolyTape k) (nonzero : interpret s b≠0) :
    (divide (seedWord s) a b).2.length≤b.length := by
  cases h : degree? b with
  | none=>
    have h' : (interpret s b).degree=⊥ := (degree_value s b).symm.trans h
    exact False.elim (nonzero (degree_eq_bot.mp h'))
  | some d=>
    have de : (interpret s b).degree=(d:WithBot ℕ) := (degree_value s b).symm.trans h
    have len := interpret_degree s b
    rw [de] at len
    rw [divide,h]
    exact (loop_rem_le _ _ _ _ _ _).trans (WithBot.coe_lt_coe.mp len).le

def fits (W B : ℕ) (a : Row k) : Prop :=
  a.rem.length≤W ∧ a.num.length≤B ∧ a.den.length≤B

theorem widen {W A B : ℕ} {x : Row k} (c : A≤B) (h : fits W A x) :
    fits W B x :=
  ⟨h.1,h.2.1.trans c,h.2.2.trans c⟩

theorem update_fits {W B : ℕ} {a b : Row k} (fa : fits W B a) (fb : fits W B b)
    (nonzero : interpret s b.rem≠0) :
    fits W (B+(divide (seedWord s) a.rem b.rem).1.length) (update (seedWord s) a b) := by
  let q := (divide (seedWord s) a.rem b.rem).1
  let r := (divide (seedWord s) a.rem b.rem).2
  have rr : (trim r).length≤W :=
    (trim_le r).trans ((divide_rem_le s a.rem b.rem nonzero).trans fb.1)
  have addFit (x y : PolyTape k) (hx : x.length≤B) (hy : y.length≤B) :
      (trim (plus x (times (seedWord s) q y))).length≤B+q.length := by
    apply (trim_le _).trans
    rw [plus_length]
    exact max_le (by omega) ((times_length _ _ _).trans (by omega))
  exact ⟨rr,addFit a.num b.num fa.2.1 fb.2.1,addFit a.den b.den fa.2.2 fb.2.2⟩

/-- Include both input rows and every subsequent row through the actual
first stop. The recursion uses the same test and update as recovery. -/
def reachedRows (f : Word) (m : ℕ) : ℕ→Row k→Row k→List (Row k)
  | 0,x,y=>[x,y]
  | fuel+1,x,y=>
    if SparseRecoveryCodec.natDegree y.rem<m then [x,y] else
      x::reachedRows f m fuel y (update f x y)

theorem frame (pos : 0<k) (m fuel W B : ℕ) (mp : 0<m) (x y : Row k)
    (order : (interpret s y.rem).degree<(interpret s x.rem).degree)
    (xFits : fits W B x) (yFits : fits W B y) :
    ∀ z∈reachedRows (seedWord s) m fuel x y,
      fits W (B+(shifts (seedWord s) m fuel x y).sum) z := by
  induction fuel generalizing x y B with
  | zero=>
    intro z h
    simp only [reachedRows,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [shifts,List.sum_nil,Nat.add_zero]
    rcases h with rfl|rfl
    · exact xFits
    · exact yFits
  | succ fuel ih=>
    by_cases low : SparseRecoveryCodec.natDegree y.rem<m
    · intro z h
      simp only [reachedRows,if_pos low,List.mem_cons,List.not_mem_nil,or_false] at h
      simp only [shifts,if_pos low,List.sum_nil,Nat.add_zero]
      rcases h with rfl|rfl
      · exact xFits
      · exact yFits
    · let next := update (seedWord s) x y
      let q := (divide (seedWord s) x.rem y.rem).1.length
      let tail := (shifts (seedWord s) m fuel y next).sum
      have nonzero : interpret s y.rem≠0 := by
        intro h
        have degree := natDegree_value s y.rem
        rw [h,natDegree_zero] at degree
        omega
      have descent : (interpret s next.rem).degree<(interpret s y.rem).degree := by
        have eq : interpret s next.rem=interpret s x.rem%interpret s y.rem :=
          congrArg SparseForwardEuclid.Row.rem (interpret_update s pos x y)
        rw [eq]
        exact EuclideanDomain.mod_lt _ nonzero
      have count : (shifts (seedWord s) m (fuel+1) x y).sum=q+tail := by
        simp only [shifts,if_neg low,List.sum_cons]
        rw [steps_native s nonzero order]
        change _=(divide (seedWord s) x.rem y.rem).1.length+tail
        rw [literal_quotient_width s nonzero order]
      have nextFits : fits W (B+q) next := update_fits s xFits yFits nonzero
      have kept : fits W (B+q) y := widen (Nat.le_add_right _ _) yFits
      intro z h
      simp only [reachedRows,if_neg low,List.mem_cons] at h
      rw [count,←Nat.add_assoc]
      rcases h with rfl|h
      · exact widen (by omega) xFits
      · exact ih (B+q) y next descent kept nextFits z h

/-- The costed executable trace, including the initial \(X^{2m}\)
row and every terminal row, fits the same \(2m+1\)-word arrays. -/
theorem actual_frame (pos : 0<k) (m : ℕ) (mp : 0<m) (reads : List (Code k)) (len : reads.length=2*m) :
    let x := first k m
    let y := second reads.reverse
    (shifts (seedWord s) m (2*m) x y).sum≤2*m ∧
    ∀ z∈reachedRows (seedWord s) m (2*m) x y,fits (2*m+1) (2*m+1) z := by
  intro x y
  have budget := actual_charge s pos m mp reads len
  change (shifts (seedWord s) m (2*m) x y).sum≤2*m at budget
  refine ⟨budget,?_⟩
  have hFirst := interpret_first s pos m
  have short := SparseScalarTranscript.degree_reversed m mp (fun i=>(reads.map s.codec).getD i 0)
  have order : (interpret s y.rem).degree<(interpret s x.rem).degree := by
    change (interpret s reads.reverse).degree<(interpretRow s (first k m)).rem.degree
    rw [reversed_reads s m mp reads len,hFirst]
    change _<(X^(2*m):s.Scalar[X]).degree
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr short)
  have nx : fits (2*m+1) 1 x := by simp [x,fits,first,shift]
  have ny : fits (2*m+1) 1 y := by simp [y,fits,second,len]
  intro z hz
  exact widen (by omega) (frame s pos m (2*m) (2*m+1) 1 mp x y order nx ny z hz)

theorem recovered_degree (pos : 0<k) (m : ℕ) (mp : 0<m) (reads : List (Code k))
    (len : reads.length=2*m) (p : PolyTape k)
    (hit : recover (seedWord s) m reads=some p) :
    (interpret s p).natDegree≤m := by
  let obs := fun i => (reads.map s.codec).getD i 0
  let P := SparseScalarTranscript.reversed m obs
  have short : P.natDegree<2*m := SparseScalarTranscript.degree_reversed m mp obs
  obtain ⟨out,outAt,stopped⟩ := SparseForwardEuclid.returns m P mp short
  have value := literal s pos m mp reads len
  rw [hit] at value
  change some (interpret s p)=SparseForwardRecovery.recover m obs at value
  unfold SparseForwardRecovery.recover at value
  change some (interpret s p)=(SparseForwardEuclid.search m P).map _ at value
  rw [outAt] at value
  have eq : interpret s p=out.den*Polynomial.C out.den.leadingCoeff⁻¹ := Option.some.inj value
  rw [eq]
  exact natDegree_mul_le.trans (by simpa only [natDegree_C,add_zero] using stopped.denSmall)

theorem replay_width (pos : 0<k) (m : ℕ) (mp : 0<m) (reads : List (Code k))
    (len : reads.length=2*m) (p : PolyTape k)
    (hit : recover (seedWord s) m reads=some p) (shape : SparseSequentialEvaluation.shape p=true) :
    (trim p.tail).length≤m := by
  obtain ⟨factor,nz⟩ := (SparseSequentialEvaluation.shape_test s p).mp shape
  let q := interpret s p.tail
  have ident : q=interpret s p /ₘ X := SparseSequentialEvaluation.shape_divisor s p
  have qne : q≠0 := by
    intro bad
    apply nz
    rw [←ident,bad,coeff_zero]
  have pdeg := recovered_degree s pos m mp reads len p hit
  have factor' : interpret s p=X*q := factor.trans (congrArg (X*·) ident.symm)
  rw [factor',natDegree_mul X_ne_zero qne,natDegree_X] at pdeg
  exact (trim_width s p.tail).trans (by change q.natDegree+1≤m; omega)

/-- `times` scales its right buffer once per coefficient of its left
buffer. These are literal field multiplications inside the loops. -/
def timesMuls {w : ℕ} : PolyTape w→PolyTape w→ℕ
  | [],_ => 0
  | _::xs,y => y.length+timesMuls xs y

theorem times_muls {w : ℕ} (x y : PolyTape w) : timesMuls x y=x.length*y.length := by
  induction x with
  | nil => simp [timesMuls]
  | cons _ x ih => simp [timesMuls,ih,Nat.add_mul,Nat.add_comm]

def cancelMuls {w : ℕ} (a b : PolyTape w) : ℕ :=
  match degree? b with
  | none => 0
  | some d => steps a d*((b.take (d+1)).length+1)

def updateMuls (f : Word) (x y : Row k) : ℕ :=
  let q := (divide f x.rem y.rem).1
  cancelMuls x.rem y.rem + timesMuls q y.num + timesMuls q y.den

theorem update_muls (f : Word) (W : ℕ) (x y : Row k) (fit : fits W W y) :
    updateMuls f x y≤steps x.rem (SparseRecoveryCodec.natDegree y.rem)*(3*W+1) := by
  unfold updateMuls cancelMuls
  cases dy : degree? y.rem with
  | none => simp [dy,divide,timesMuls]
  | some d =>
    simp only [dy,divide,quotient_length,times_muls,SparseRecoveryCodec.natDegree,Option.getD_some]
    rw [←Nat.mul_add,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    have short : (y.rem.take (d+1)).length≤W := by rw [List.length_take]; exact (Nat.min_le_right _ _).trans fit.1
    have num := fit.2.1
    have den := fit.2.2
    omega

def recoveryMuls (f : Word) (m : ℕ) : ℕ→Row k→Row k→ℕ
  | 0,_,y => if SparseRecoveryCodec.natDegree y.rem<m then y.den.length else 0
  | fuel+1,x,y => if SparseRecoveryCodec.natDegree y.rem<m then y.den.length else
    updateMuls f x y+recoveryMuls f m fuel y (update f x y)

def recoveryInverses (f : Word) (m : ℕ) : ℕ→Row k→Row k→ℕ
  | 0,_,y => if SparseRecoveryCodec.natDegree y.rem<m then 1 else 0
  | fuel+1,x,y => if SparseRecoveryCodec.natDegree y.rem<m then 1 else
    (if (degree? y.rem).isSome then 1 else 0)+recoveryInverses f m fuel y (update f x y)

theorem first_mem (f : Word) (m fuel : ℕ) (x y : Row k) :
    x∈reachedRows f m fuel x y := by
  cases fuel with
  | zero => exact List.mem_cons_self
  | succ fuel => unfold reachedRows; split <;> exact List.mem_cons_self

theorem second_mem (f : Word) (m fuel : ℕ) (x y : Row k) :
    y∈reachedRows f m fuel x y := by
  cases fuel with
  | zero => exact List.mem_cons_of_mem _ (List.mem_cons_self)
  | succ fuel =>
    unfold reachedRows
    split
    · exact List.mem_cons_of_mem _ (List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (first_mem _ _ _ _ _)

theorem recovery_muls_le (f : Word) (m fuel W : ℕ) (x y : Row k)
    (widths : ∀ z∈reachedRows f m fuel x y,fits W W z) :
    recoveryMuls f m fuel x y≤(shifts f m fuel x y).sum*(3*W+1)+W := by
  induction fuel generalizing x y with
  | zero =>
    have fit := widths y (second_mem f m 0 x y)
    simp only [recoveryMuls,shifts,List.sum_nil,zero_mul,zero_add]
    split
    · exact fit.2.2
    · exact Nat.zero_le _
  | succ fuel ih =>
    have fit := widths y (second_mem f m (fuel+1) x y)
    by_cases stop : SparseRecoveryCodec.natDegree y.rem<m
    · simpa only [recoveryMuls,shifts,if_pos stop,List.sum_nil,zero_mul,zero_add] using fit.2.2
    · have inner : ∀ z∈reachedRows f m fuel y (update f x y),fits W W z := by
        intro z hz
        apply widths z
        rw [reachedRows,if_neg stop]
        exact List.mem_cons_of_mem _ hz
      have h := ih y (update f x y) inner
      simp only [recoveryMuls,shifts,if_neg stop,List.sum_cons,Nat.add_mul,Nat.add_assoc]
      exact Nat.add_le_add (update_muls f W x y fit) h

theorem recovery_inverses_le (f : Word) (m fuel : ℕ) (x y : Row k) :
    recoveryInverses f m fuel x y≤fuel+1 := by
  induction fuel generalizing x y with
  | zero =>
    unfold recoveryInverses
    split <;> omega
  | succ fuel ih =>
    unfold recoveryInverses
    split
    · omega
    · have h := ih y (update f x y)
      split <;> omega

/-- Exact loop counts with a quadratic cap on field multiplications,
and a linear cap on field inversions, for the actual recovery input. -/
theorem actual_operations (pos : 0<k) (m : ℕ) (mp : 0<m) (reads : List (Code k)) (len : reads.length=2*m) :
    let f := seedWord s
    let x := first k m
    let y := second reads.reverse
    let W := 2*m+1
    recoveryMuls f m (2*m) x y≤(2*m)*(3*W+1)+W ∧ recoveryInverses f m (2*m) x y≤2*m+1 := by
  intro f x y W
  obtain ⟨q,rows⟩ := actual_frame s pos m mp reads len
  exact ⟨(recovery_muls_le f m (2*m) W x y rows).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ q) _),recovery_inverses_le f m (2*m) x y⟩

end BitSparseRecovery
set_option linter.hashCommand false in
#print axioms BitSparseRecovery.actual_frame
set_option linter.hashCommand false in
#print axioms BitSparseRecovery.replay_width
set_option linter.hashCommand false in
#print axioms BitSparseRecovery.actual_operations
