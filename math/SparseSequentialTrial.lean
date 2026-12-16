module

public import SparseSequentialEvaluation

@[expose] public section

/-! Astra 6.2. Final bit check on the actual sparse matrix and full
literal solver tape, including every rejection. -/
namespace SparseSequentialTrial
open Polynomial SparseSolverField SparseBitPolynomial SparseBitField
open SparseSequentialJoin SparseSequentialProducts SparsePrintedIteration SparseSequentialBits
open SparseRecoveryCodec SparseSequentialEvaluation SparseBinaryKrylov
open scoped Polynomial

def atCoordinate {V : Type*} [Zero V] (x : List (ℕ×V)) (i : ℕ) : V :=
  (x.getD i (0,0)).2

def zeroField {k : ℕ} (x : Tape k) : Bool := x.all (fun p=>isZeroCode p.2)

def zeroBinary (x : List (ℕ×ZMod 2)) : Bool := x.all (fun p=>decide (p.2=0))

def mark {k : ℕ} (x : Tape k) (i : ℕ) : Option (Fin k) :=
  (List.finRange k).find? (fun j=>decide (atCoordinate x i j=1))

def project {k : ℕ} (x : Tape k) (j : Fin k) : List (ℕ×ZMod 2) :=
  x.map (fun p=>(p.1,p.2 j))

def check {k : ℕ} (c : ℕ) (backward : List (ℕ×ℕ)) (i : ℕ) (z : Tape k) :
    Option (List (ℕ×ZMod 2)) :=
  if zeroField (dense c backward z) && !isZeroCode (atCoordinate z i) then
    (mark z i).bind (fun j=>
      let x := project z j
      if atCoordinate x i=1 ∧ zeroBinary (dense c backward x)=true then some x else none)
  else none

def trial {k : ℕ} (f : Word) (r c : ℕ) (forward backward : List (ℕ×ℕ)) (i : ℕ)
    (d e v u : Tape k) : Option (List (ℕ×ZMod 2)) :=
  let reads := observations f r c forward backward d e u (2*r) v
  (SparseRecoveryEuclid.recover f r reads).bind (fun p=>
    if shape p then
      check c backward i (evaluate f r c forward backward d e (SparseRecoveryEuclid.trim p.tail) v)
    else none)

variable {k : ℕ} (s : Seed k)

theorem at_coordinates {V : Type*} [Zero V] {n : ℕ} (v : Fin n→V) (i : Fin n) :
    atCoordinate (coordinates v) i.val=v i := by
  have lt : i.val<(coordinates v).length := by rw [coordinates_length]; exact i.isLt
  rw [atCoordinate,List.getD_eq_get _ _ ⟨_,lt⟩,coordinates_get]

theorem at_encoded {n : ℕ} (v : Fin n→s.Scalar) (i : Fin n) :
    atCoordinate (encoded s v) i.val=s.codec.symm (v i) :=
  at_coordinates _ _

theorem zero_encoded {n : ℕ} (v : Fin n→s.Scalar) :
    zeroField (encoded s v)=true ↔ v=0 := by
  simp only [zeroField,encoded,coordinates,List.all_eq_true,List.mem_map,Prod.snd]
  constructor
  · intro h
    funext i
    have e := h _ ⟨i,List.mem_finRange i,rfl⟩
    have own := (zero_iff s (s.codec.symm (v i))).mp e
    change v i = 0
    simpa only [Equiv.apply_symm_apply] using own
  · intro e a h
    obtain ⟨i,_,rfl⟩ := h
    exact (zero_iff s _).mpr (by rw [Equiv.apply_symm_apply,e]; rfl)

theorem zero_coordinates {n : ℕ} (v : Fin n→ZMod 2) :
    zeroBinary (coordinates v)=true ↔ v=0 := by
  simp only [zeroBinary,coordinates,List.all_eq_true,decide_eq_true_eq,List.mem_map]
  constructor
  · intro h
    funext i
    exact h _ ⟨i,List.mem_finRange i,rfl⟩
  · rintro rfl a ⟨i,_,rfl⟩
    rfl

theorem compose_zero {V R : Type*} [Zero V] {n : ℕ} (e : Fin n≃R) (v : R→V) :
    v ∘ e=0 ↔ v=0 := by
  constructor
  · intro h
    funext r
    have z := congrFun h (e.symm r)
    change v r = 0
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using z
  · rintro rfl
    rfl

section Physical
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable {A : Matrix R C (ZMod 2)} (P : Pattern A)

theorem check_exact (i : R) (z : R→s.Scalar) :
    check (Fintype.card C) (backwardEdges P) (P.rowOrder i).val
      (encoded s (z ∘ P.rowOrder.symm)) =
      (P.checkedSparse s.basis i z).map (fun x=>coordinates (x ∘ P.rowOrder.symm)) := by
  unfold check Pattern.checkedSparse
  rw [backward_encoded s P,at_encoded]
  have gate : (zeroField (encoded s (P.backward z ∘ P.colOrder.symm)) &&
        !isZeroCode (s.codec.symm ((z ∘ P.rowOrder.symm) (P.rowOrder i))))=true ↔
      P.backward z=0 ∧ z i≠0 := by
    rw [Bool.and_eq_true,zero_encoded s,compose_zero]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    have h := not_congr (zero_iff s (s.codec.symm (z i)))
    rw [Equiv.apply_symm_apply] at h
    cases e : isZeroCode (s.codec.symm (z i)) <;> simp_all
  by_cases physical : P.backward z=0 ∧ z i≠0
  · rw [if_pos (gate.mpr physical),if_pos physical]
    have marked :
        mark (encoded s (z ∘ P.rowOrder.symm)) (P.rowOrder i).val=firstMark s.basis i z := by
      rw [mark,at_encoded,firstMark_as_find]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      rfl
    rw [marked]
    cases firstMark s.basis i z with
    | none => rfl
    | some j =>
      let x := coordinate s.basis j z
      have eq : project (encoded s (z ∘ P.rowOrder.symm)) j=coordinates (x ∘ P.rowOrder.symm) := by
        simp only [project,encoded,coordinates,List.map_map,Function.comp_def]
        rfl
      simp only [Option.bind_some,eq,at_coordinates,actual_dense_backward,zero_coordinates,compose_zero,
        Function.comp_apply,Equiv.symm_apply_apply]
      change (if x i=1 ∧ P.backward (F:=ZMod 2) x=0 then some (coordinates (x ∘ P.rowOrder.symm)) else none)
        = (if x i=1 ∧ P.backward (F:=ZMod 2) x=0 then some x else none).map _
      split <;> rfl
  · rw [if_neg (fun e=>physical (gate.mp e)),if_neg physical]
    rfl

private theorem observations_length (f : Word) (r c : ℕ) (fw bw : List (ℕ×ℕ))
    (d e u : Tape k) (n : ℕ) (x : Tape k) :
    (observations f r c fw bw d e u n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [observations,List.length_cons,ih]

private theorem exact_width (q : PolyTape k) (nz : interpret s q≠0) :
    (SparseRecoveryEuclid.trim q).length=(interpret s (SparseRecoveryEuclid.trim q)).natDegree+1 := by
  have eq := SparseRecoveryEuclid.interpret_trim s q
  have a := SparseRecoveryEuclid.trim_width s q
  have b := interpret_degree s (SparseRecoveryEuclid.trim q)
  rw [eq,degree_eq_natDegree nz] at b
  have le : (interpret s q).natDegree<(SparseRecoveryEuclid.trim q).length := WithBot.coe_lt_coe.mp b
  rw [eq]
  omega

theorem actual_bits (pos : 0<k) (i : R) (d : R→s.Scalar) (e : C→s.Scalar) (v u : R→s.Scalar) :
    trial (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (P.rowOrder i).val (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      (encoded s (v ∘ P.rowOrder.symm)) (encoded s (u ∘ P.rowOrder.symm)) =
      (P.trialSparse s.basis i d e v u).map (fun x=>coordinates (x ∘ P.rowOrder.symm)) := by
  let m := Fintype.card R
  have mp : 0<m := Fintype.card_pos_iff.mpr ⟨i⟩
  let reads := observations (seedWord s) m (Fintype.card C) (forwardEdges P) (backwardEdges P)
    (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
    (encoded s (u ∘ P.rowOrder.symm)) (2*m) (encoded s (v ∘ P.rowOrder.symm))
  have len : reads.length=2*m := observations_length _ _ _ _ _ _ _ _ _ _
  have seen := SparseRecoveryEuclid.literal s pos m mp reads len
  have actual : reads.map s.codec = P.observe d e u (2*m) v := actual_observations s P d e u _ v
  rw [actual] at seen
  unfold trial Pattern.trialSparse
  simp only [buffer_eq]
  change (SparseRecoveryEuclid.recover (seedWord s) m reads).bind _= _
  rw [←seen]
  cases SparseRecoveryEuclid.recover (seedWord s) m reads with
  | none => rfl
  | some p =>
    simp only [Option.map_some,Option.bind_some]
    have eq : interpret s (SparseRecoveryEuclid.trim p.tail)=interpret s p /ₘ X :=
      (SparseRecoveryEuclid.interpret_trim s p.tail).trans (shape_divisor s p)
    by_cases good : shape p=true
    · have real := (shape_test s p).mp good
      have nz : interpret s p.tail≠0 := by
        intro zero
        apply real.2
        rw [←shape_divisor s p,zero,coeff_zero]
      rw [if_pos good,if_pos real,evaluate_exact s P d e _ v (exact_width s p.tail nz),eq,check_exact s P]
    · rw [if_neg good,if_neg (fun real=>good ((shape_test s p).mpr real))]
      rfl

end Physical
end SparseSequentialTrial
#print axioms SparseSequentialTrial.actual_bits
