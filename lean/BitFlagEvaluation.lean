module

public import BitPrivateRawWidth
public import BitFlagLists
public import BitPublicOrderClock

@[expose] public section

/-! Astra 6.2. Cost sign evaluation using repeated integer products. The
degree bounds each power loop; alternating coefficients cannot enlarge a
partial sum beyond the sum of the absolute values already visited. -/
namespace BitFlagEvaluation
open BitSparsePaidFold
set_option autoImplicit false
set_option maxHeartbeats 1500000

def power (a : ℕ) (n : ℕ) : Paid (a^n) (4*n+1) :=
  match n with
  | 0 => ⟨1,1,rfl,le_rfl⟩
  | n+1 => by
    let p := power a n
    refine ⟨BitPublicOrderClock.orderedProduct p.value a,p.work+4,?_,?_⟩
    · rw [BitPublicOrderClock.ordered_value,p.agrees,pow_succ]
    · have h := p.fits; omega

def term {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ×ℕ) (i : Fin (d+1)) :=
  F i*(v.1:ℤ)^i.val*(v.2:ℤ)^(d-i.val)

def one {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ×ℕ) (i : Fin (d+1)) : Paid (term F v i) (4*d+12) := by
  let x := power v.1 i.val
  let y := power v.2 (d-i.val)
  let lower := BitPublicOrderClock.signedProduct (F i) (x.value:ℤ)
  refine ⟨BitPublicOrderClock.signedProduct lower (y.value:ℤ),x.work+y.work+10,?_,?_⟩
  · simp only [lower,term,BitPublicOrderClock.signed_value,x.agrees,y.agrees,Nat.cast_pow]
  · have hx := x.fits; have hy := y.fits; omega

def sum {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ×ℕ) (is : List (Fin (d+1))) :
    Paid ((is.map (term F v)).sum) (is.length*(4*d+17)+1) :=
  match is with
  | [] => by simpa using charge (0:ℤ) 1
  | i::is => by
    let t := one F v i
    let r := sum F v is
    refine ⟨t.value+r.value,t.work+r.work+5,?_,?_⟩
    · simpa only [List.map_cons,List.sum_cons] using congrArg₂ (·+·) t.agrees r.agrees
    · have ht := t.fits; have hr := r.fits
      simp only [List.length_cons,Nat.succ_mul]; nlinarith only [ht,hr]

def value {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ×ℕ) :
    Paid (LiteralPublicFlags.evaluation F v.1 v.2) ((d+1)*(4*d+22)+1) := by
  let p := sum F v (List.finRange (d+1))
  refine ⟨p.value,p.work+5*(d+1),?_,?_⟩
  · rw [p.agrees,←List.ofFn_eq_map]; rfl
  · have h : p.work≤(d+1)*(4*d+17)+1 := p.fits.trans_eq
      (congrArg (fun n=>n*(4*d+17)+1) (List.length_finRange (n := d+1)))
    nlinarith only [h]

theorem partial_bound {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ×ℕ) (C V : ℕ)
    (hf : ∀i,(F i).natAbs≤C) (hx : v.1≤V) (hy : v.2≤V) (is : List (Fin (d+1))) :
    ((is.map (term F v)).sum).natAbs≤ is.length*(C*V^d) := by
  induction is with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (BitPrivateRawWidth.term_bound F v C V hf hx hy i) ih).trans_eq (Nat.add_comm _ _))

end BitFlagEvaluation
set_option linter.hashCommand false in
#print axioms BitFlagEvaluation.value
set_option linter.hashCommand false in
#print axioms BitFlagEvaluation.partial_bound
