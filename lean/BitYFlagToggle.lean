module

public import BitYFlagRational

@[expose] public section

/-! Reduce a short row by toggling its live keys. This computes the
very same sorted list as merge, combine and filter in SparseParityRuns. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open SparseParityRuns
variable {α : Type} (code : α→ℕ)

def toggle (a : α) : List α→List α
  | [] => [a]
  | b::bs => if code a < code b then a::b::bs
    else if code b < code a then b::toggle a bs else bs

theorem toggle_size (a : α) (xs : List α) :
    (toggle code a xs).length≤xs.length+1 := by
  induction xs with
  | nil => simp [toggle]
  | cons b bs ih => rw [toggle]; split_ifs <;> simp only [List.length_cons] <;> omega

def order (a b : α) := code a<code b

theorem toggled (inj : Function.Injective code) (a : α) (xs : List α) (h : xs.Pairwise (order code)) :
    (toggle code a xs).Pairwise (order code) ∧
    ∀ b, b∈toggle code a xs ↔ ((b=a∧b∉xs) ∨ (b≠a∧b∈xs)) := by
  induction xs with
  | nil => simp [toggle]
  | cons b bs ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨sorted,mem⟩ := ih tail
    have missing : b∉bs := fun hb=>Nat.lt_irrefl _ (all b hb)
    rw [toggle]
    split
    · rename_i lt
      have above (c : α) (hc : c∈b::bs) : code a<code c := by
        rcases List.mem_cons.mp hc with rfl|hc
        · exact lt
        · exact Nat.lt_trans lt (all c hc)
      refine ⟨List.pairwise_cons.mpr ⟨above,h⟩,fun c=>?_⟩
      have hc : c=a→c∉b::bs := by
        rintro rfl hc
        exact Nat.lt_irrefl _ (above _ hc)
      rw [List.mem_cons]
      tauto
    · split
      · rename_i lt
        constructor
        · refine List.pairwise_cons.mpr ⟨?_,sorted⟩
          intro c hc
          rcases (mem c).mp hc with ⟨rfl,_⟩|⟨_,hc⟩
          · exact lt
          · exact all _ hc
        · intro c
          have nc : c=b→c≠a := by rintro rfl rfl; exact Nat.lt_irrefl _ lt
          simp only [List.mem_cons,mem]; tauto
      · have eq : a=b := inj (by omega)
        subst a
        refine ⟨tail,fun c=>?_⟩
        have nc : c=b→c∉bs := by rintro rfl; exact missing
        simp only [List.mem_cons]
        tauto

theorem sorted (xs : List (Entry α)) : (flags code xs).Pairwise (order code) := by
  let r := fun p q : Entry α=>code p.1≤code q.1
  let _ : Std.Total r := ⟨fun _ _=>le_total _ _⟩
  let _ : IsTrans (Entry α) r := ⟨fun _ _ _ h h'=>Nat.le_trans h h'⟩
  have sorted : (xs.mergeSort (fun p q=>code p.1≤code q.1)).Pairwise r :=
    List.pairwise_mergeSort' _ _
  exact List.Pairwise.map Prod.fst (fun _ _ h=>h)
    ((combined_strict code sorted).filter (fun p : Entry α=>decide (p.2≠0)))

theorem reduced (inj : Function.Injective code) (a : α) (v : ZMod 2) (xs : List (Entry α)) :
    flags code ((a,v)::xs) =
      if v=0 then flags code xs else toggle code a (flags code xs) := by
  let _ : Std.Irrefl (order code) := ⟨fun _=>Nat.lt_irrefl _⟩
  let _ : Std.Antisymm (order code) := ⟨fun _ _ l h=>False.elim (Nat.lt_asymm l h)⟩
  obtain ⟨h,mem⟩ := toggled code inj a _ (sorted code xs)
  apply (sorted code _).eq_of_mem_iff (by split; exact sorted code xs; exact h)
  intro b
  have step : weight code b ((a,v)::xs) =
      (if code a=code b then v else 0)+weight code b xs := by
    simp [weight]
  rw [mem_flags code inj,step]
  rcases BitYSparseCode.bits_cases v with rfl|rfl
  · simp only [↓reduceIte,ite_self,zero_add,mem_flags code inj]
  · rw [ite_eq_right one_ne_zero,mem,mem_flags code inj]
    by_cases eq : b=a
    · subst b
      rcases BitYSparseCode.bits_cases (weight code a xs) with e|e <;> rw [e] <;> simp
      decide
    · rw [ite_eq_right (fun h=>eq (inj h.symm))]
      simp [eq]

theorem reduced_size (inj : Function.Injective code) (xs : List (Entry α)) :
    (flags code xs).length≤xs.length := by
  induction xs with
  | nil => simp [flags,combine]
  | cons p xs ih =>
    rcases p with ⟨a,v⟩
    rw [reduced code inj,List.length_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    · exact (toggle_size ..).trans (Nat.succ_le_succ ih)

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.reduced_size
