module

public import BitYProbeCountWalk
public import BitProbeDensePaid

@[expose] public section

/-! Signed coefficient addresses are charged both in the reduction map
and in the width computation used by the source bill. -/
namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitYCost BitCantorDenseCoefficients
open BitYMetadata (Signed)
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
variable {S U : Type} {e : S → T} {w p d : S → ℕ} {F : ∀ s, FieldIncidences.Form (d s)}

theorem coeff_int {z : S → ℤ} (m : Modulus e w p) (h : Signed e w z) :
    Coeff e w p (fun s => (z s : ZMod (p s))) := by
  have pos := Coeff.ofNat m h.abs
  have neg := coeff_neg m pos
  have t : Fast e w (fun s => .bit (decide (z s<0))) := by
    refine (fstFast h.fast).output_eq fun s => ?_
    cases z s with
    | ofNat k => rw [decide_eq_false (show ¬ Int.ofNat k < 0 from not_lt.mpr (Int.ofNat_nonneg _))]; rfl
    | negSucc k => rw [decide_eq_true (show Int.negSucc k < 0 by omega)]; rfl
  refine ⟨(chooseBit t neg.fast pos.fast).output_eq fun s => ?_⟩
  cases z s with
  | ofNat k => simp
  | negSucc k =>
    rw [decide_eq_true (show Int.negSucc k < 0 by omega),ite_eq_left rfl]
    change residue (p s) (-(↑(k+1) : ZMod (p s))) =
      residue (p s) ((-((k+1:ℕ):ℤ) : ℤ) : ZMod (p s))
    rw [Int.cast_neg,Int.cast_natCast]

structure FormCalls (e : S → T) (w d : S → ℕ) (F : ∀ s, FieldIncidences.Form (d s)) : Prop where
  deg : Num e w d
  len : Small w d
  coeff : Signed (rowIn e (fun s => d s+1)) (fun u => w u.1) (fun u => F u.1 u.2)
  bounded : ∃ B, Small w B ∧ ∀ s i, (F s i).natAbs.size ≤ B s

theorem FormCalls.create {B K : S → ℕ} {f : S → T} (deg : Num e w d) (len : Small w d)
    (src : Fast e w f) (fee : Small w K) (cost : ∀ s (i : Fin (d s+1)), Call (f s) (num i.val) (integer (F s i)) (K s))
    (small : Small w B) (bound : ∀ s i, (F s i).natAbs.size ≤ B s) :
    FormCalls e w d F := by
  let r := fun u : Index (fun s => d s+1) => u.1
  have input := rowInput e w (fun s => d s+1)
  exact ⟨deg,len,⟨(small.pull r).mono (fun u => bound u.1 u.2),
    request (Fast.bind r input.left src) input.right (fee.pull r) (fun u => cost u.1 u.2)⟩,
    B,small,bound⟩

theorem FormCalls.pull (h : FormCalls e w d F) (r : U → S) :
    FormCalls (e ∘ r) (w ∘ r) (d ∘ r) (fun u => F (r u)) := by
  obtain ⟨B,sm,hb⟩ := h.bounded
  let v := fun u : Index (fun u => d (r u)+1) =>
    (⟨r u.1,u.2⟩ : Index (fun s => d s+1))
  exact ⟨⟨h.deg.width.pull r,h.deg.fast.pull r⟩,h.len.pull r,
    ⟨h.coeff.width.pull v,h.coeff.fast.pull v⟩,B ∘ r,sm.pull r,fun u => hb (r u)⟩

theorem FormCalls.reduce (h : FormCalls e w d F) (m : Modulus e w p) :
    DW e w p (fun s => BitProbeDenseProposal.reduced (F s) (p s)) := by
  refine ⟨(h.len.add (.const 1)).mono (fun s => ?_),?_⟩
  · simp only [BitProbeDenseProposal.reduced,fromFn,List.length_ofFn,le_refl]
  let r := fun u : Index (fun s => d s+1) => u.1
  have src := rowInput e w (fun s => d s+1)
  have mod : Modulus (rowIn e (fun s => d s+1)) (fun u => w u.1) (fun u => p u.1) :=
    ⟨fun u => m.large _,m.num.bind r src.left⟩
  have code := coeff_int mod h.coeff
  exact (tabulate (fun s i => residue (p s) (F s i : ZMod (p s))) (h.deg.add (.const 1))
    (h.len.add (.const 1)) code.fast).output_eq (fun s => (tab_dense _).symm)

theorem max_fold (a : List ℕ) (v c : ℕ) :
    a.foldr max (max c v) = max c (a.foldr max v) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [List.foldr_cons,List.foldr_cons,ih]
    omega

theorem max_both (a : List ℕ) (v : ℕ) :
    a.foldl max v = a.foldr max v := by
  induction a generalizing v with
  | nil => rfl
  | cons i a ih =>
    rw [List.foldl_cons,ih,List.foldr_cons,max_comm v i,max_fold]

theorem max_bound (a : List ℕ) {B : ℕ} (h : ∀ x ∈ a, x≤B) :
    a.foldr max 1 ≤ B+1 := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [List.foldr_cons]
    exact max_le ((h i List.mem_cons_self).trans (Nat.le_succ _))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem FormCalls.width (h : FormCalls e w d F) :
    Num e w (fun s => BitProbeDensePaid.width (F s)) := by
  let values := fun s => List.ofFn fun i => (F s i).natAbs.size
  let r := fun s j => ((values s).drop j).foldr max 1
  obtain ⟨B,sm,hb⟩ := h.bounded
  have fit (s : S) (j : ℕ) : r s j ≤ B s + 1 := by
    apply max_bound
    intro x hx
    have h' := List.mem_of_mem_drop hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h'
    exact hb _ _
  have eq : (fun s => BitProbeDensePaid.width (F s)) = (fun s => r s 0) := by
    funext s
    exact max_both _ _
  rw [eq]
  apply Num.of_small ((sm.add (.const 1)).mono (fun s => fit s _))
  let n := fun s => d s+1
  let out := fun s i => num (r s i)
  apply suffixFold out (h.deg.add (.const 1)) (h.len.add (.const 1))
  · refine (Fast.const (num 1)).output_eq fun s => ?_
    dsimp only [out,r]
    rw [List.drop_eq_nil_of_le (show (values s).length ≤ d s+1 by rw [show (values s).length=d s+1 from List.length_ofFn])]
    rfl
  have src : Fast (suffixIn e n out) (fun u => w u.1)
      (fun u => .pair (e u.1) (.pair (num u.2.val) (out u.1 (u.2.val+1)))) := .input
  let j := fun u : Index n => u.1
  have prev : Num (suffixIn e n out) (fun u => w u.1) (fun u => r u.1 (u.2.val+1)) :=
    Num.of_small (((sm.add (.const 1)).pull j).mono (fun u => fit _ _)) src.right.right
  have v := h.coeff.abs.size.bind id (src.left.pair src.right.left)
  refine (v.branch prev prev v).fast.output_eq fun u => ?_
  simp only [id_eq,out,r,values]
  rw [List.drop_eq_getElem_cons (show u.2.val < (values u.1).length by rw [show (values u.1).length=d u.1+1 from List.length_ofFn]; exact u.2.isLt),
    List.getElem_ofFn,List.foldr_cons]
  split
  · rename_i h
    exact congrArg num (max_eq_right h).symm
  · rename_i h
    exact congrArg num (max_eq_left (le_of_not_ge h)).symm

end BitYProbeCount
#print axioms BitYProbeCount.FormCalls.width
