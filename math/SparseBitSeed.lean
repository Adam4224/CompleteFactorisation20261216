module

public import SparseBitGcd

@[expose] public section

/-! Astra 6.2. Literal first-success field seed search. It visits the
same binary monic candidates in the same order as the verified solver
and uses only reduced squarings and bounded binary gcds. -/
namespace SparseBitSeed
open Polynomial SparseSolverField SparseBitPolynomial
open SparseFieldSeedCheck SparseFieldSeedSearch
open scoped Polynomial

def Xword : Word := [0,1]

theorem value_Xword : value Xword=(X:BPoly) := by simp [Xword,value]

def frobenius (f : Word) : ℕ→Word
  | 0 => SparseBitGcd.rem Xword f
  | n+1 =>
    let x := frobenius f n
    SparseBitGcd.rem (mul x x) f

theorem frobenius_value {f : Word} (monic : (value f).Monic) (n : ℕ) :
    value (frobenius f n)=squareResidue (value f) n := by
  induction n with
  | zero => rw [frobenius,squareResidue,SparseBitGcd.rem_value,value_Xword,modByMonic_eq_mod _ monic]
  | succ n ih =>
    rw [frobenius,squareResidue,SparseBitGcd.rem_value,value_mul,ih,pow_two,modByMonic_eq_mod _ monic]

def check (f : Word) (k : ℕ) : Bool :=
  (List.range (k/2)).all (fun i=>
    decide (SparseBitGcd.natDegree (SparseBitGcd.gcd f (add (frobenius f (i+1)) Xword))=0))

private theorem add_X (p : BPoly) : p+X=p-X := by
  have char : (2:BPoly)=0 := by
    have e := congrArg (Polynomial.C (R:=ZMod 2)) (show (2:ZMod 2)=0 by decide)
    change Polynomial.C (2 : ZMod 2) = Polynomial.C 0 at e
    rwa [map_ofNat, map_zero] at e
  have eq : (X:BPoly)=-X := by
    apply eq_neg_of_add_eq_zero_left
    rw [←two_mul,char,zero_mul]
  nth_rw 1 [eq]
  exact (sub_eq_add_neg p X).symm

theorem check_value {f : Word} {k : ℕ} (monic : (value f).Monic) (deg : (value f).natDegree=k) :
    check f k=irreducibilityCheck (value f) := by
  unfold check irreducibilityCheck
  rw [deg]
  apply congrArg (List.all (List.range (k/2)))
  funext i
  rw [SparseBitGcd.natDegree_value,SparseBitGcd.gcd_value,value_add,frobenius_value monic,
    value_Xword,add_X]

def lowWords : ℕ→List Word
  | 0 => [[]]
  | n+1 =>
    let prev := lowWords n
    prev.map (fun w=>w++[0]) ++ prev.map (fun w=>w++[1])

theorem lowWords_length (n : ℕ) : (lowWords n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lowWords,List.length_append,List.length_map,ih,pow_succ]
    omega

theorem lowWords_width {n : ℕ} {w : Word} (mem : w∈lowWords n) : w.length=n := by
  induction n generalizing w with
  | zero => simp [lowWords] at mem; simp [mem]
  | succ n ih =>
    simp only [lowWords,List.mem_append] at mem
    rcases mem with left|right
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp left
      simp [ih h]
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp right
      simp [ih h]

private theorem value_append (w : Word) (b : ZMod 2) :
    value (w++[b])=value w+X^w.length*C b := by
  induction w with
  | nil => simp [value]
  | cons x xs ih =>
    change value (x::(xs++[b]))=_
    simp only [List.length_cons,value,ih,pow_succ',mul_add]
    ring

theorem lowWords_value (n : ℕ) : (lowWords n).map value=low n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lowWords,low,List.map_append,List.map_map]
    have left : (lowWords n).map (value ∘ (fun w=>w++[0]))=(lowWords n).map value := by
      apply List.map_congr_left
      intro x _
      simp [value_append]
    have right : (lowWords n).map (value ∘ (fun w=>w++[1]))=
        ((lowWords n).map value).map (fun p=>p+X^n) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro w mem
      simp [value_append,lowWords_width mem]
    rw [left,right,ih]

def candidates (k : ℕ) : List Word := (lowWords k).map (fun w=>w++[1])

theorem candidate_length (k : ℕ) : (candidates k).length=2^k := by
  simp only [candidates,List.length_map,lowWords_length]

theorem candidate_value (k : ℕ) :
    (candidates k).map value=SparseFieldSeedSearch.candidates k := by
  simp only [candidates,SparseFieldSeedSearch.candidates,←lowWords_value k,List.map_map]
  apply List.map_congr_left
  intro w mem
  simp [value_append,lowWords_width mem,add_comm]

def search (k : ℕ) : List Word→Option Word
  | [] => none
  | w::ws => if check w k then some w else search k ws

theorem search_value (k : ℕ) (ws : List Word)
    (monic : ∀ w∈ws,(value w).Monic)
    (degree : ∀ w∈ws,(value w).natDegree=k) :
    (search k ws).map value=SparseFieldSeedSearch.search (ws.map value) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have same := check_value (monic w (List.mem_cons_self)) (degree w (List.mem_cons_self))
    simp only [search,SparseFieldSeedSearch.search,List.map_cons,same]
    split
    · rfl
    · exact ih (fun v m=>monic v (List.mem_cons_of_mem _ m)) (fun v m=>degree v (List.mem_cons_of_mem _ m))

theorem tried (k : ℕ) (pos : 0<k) :
    (search k (candidates k)).map value=some (picked k pos).f := by
  have mem (w : Word) (inside : w∈candidates k) : value w∈SparseFieldSeedSearch.candidates k := by
    rw [←candidate_value]; exact List.mem_map_of_mem (f := value) inside
  rw [search_value, candidate_value, exact_picked]
  · exact fun w ins=>(candidate_sound (mem w ins)).1
  · exact fun w ins=>(candidate_sound (mem w ins)).2

theorem picks (k : ℕ) (pos : 0<k) :
    ∃ word,search k (candidates k)=some word ∧ value word=(picked k pos).f := by
  have h := tried k pos
  cases e : search k (candidates k) with
  | none => simp [e] at h
  | some w => exact ⟨w,rfl,by simpa [e] using h⟩

private theorem search_mem (k : ℕ) (l : List Word) {w : Word} (hit : search k l=some w) : w∈l := by
  induction l with
  | nil => cases hit
  | cons x xs ih =>
    simp only [search] at hit
    split at hit
    · exact (Option.some.inj hit) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hit)

theorem exact_word (k : ℕ) (pos : 0<k) :
    search k (candidates k)=some (SparseBitField.seedWord (picked k pos)) := by
  obtain ⟨w,hit,hvalue⟩ := picks k pos
  have hmem := search_mem _ _ hit
  obtain ⟨u,mem,eq⟩ := List.mem_map.mp hmem
  have len : w.length=k+1 := by
    rw [←eq,List.length_append,lowWords_width mem]
    rfl
  let s := picked k pos
  let v := SparseBitField.seedWord s
  have eqLen : w.length=v.length := by simp [len,v,SparseBitField.seedWord]
  have poly : value w=value v := hvalue.trans (SparseBitField.seedWord_value s).symm
  have exactData : w=v := by
    apply List.ext_get eqLen
    intro i wpos vpos
    have same := congrArg (fun p : BPoly=>p.coeff i) poly
    change (value w).coeff i=(value v).coeff i at same
    rw [coeff_value,coeff_value,List.getD_eq_get _ _ ⟨_,wpos⟩,List.getD_eq_get _ _ ⟨_,vpos⟩] at same
    exact same
  exact hit.trans (congrArg some exactData)
end SparseBitSeed
#print axioms SparseBitSeed.picks
