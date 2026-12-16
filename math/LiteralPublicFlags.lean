module

public import RetainedBitRationalPreparation
public import NativeProbeParameters
public import KalaiTonelli
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Astra 6.2. Produce the actual sparse flags without proposition oracles.
The bad integer is an ordinary divisibility test on the verified factor
list, and the probe bit is an ordinary binary modular power. -/
namespace LiteralPublicFlags
open NativeMixedLedger NativeInitializedField NativePrintedExtras
open PublicDependencyLedger MainInternalRequestLoop
open FifthSourceIncidence (pointSlope)
open scoped Classical BigOperators
set_option maxHeartbeats 8400000
set_option maxRecDepth 22000

def binaryPow {R : Type*} [Monoid R] (x : R) : ℕ→R :=
  Nat.binaryRec 1 (fun bit _ y=>if bit then y*y*x else y*y)

theorem binary_pow {R : Type*} [Monoid R] (x : R) (n : ℕ) : binaryPow x n=x^n := by
  induction' n using Nat.binaryRec with bit n ih
  · simp [binaryPow,Nat.binaryRec_zero]
  · rw [binaryPow,Nat.binaryRec_eq]
    · change (if bit then binaryPow x n*binaryPow x n*x else binaryPow x n*binaryPow x n)=x^Nat.bit bit n
      rw [ih]
      cases bit <;> simp [Nat.bit_val,two_mul,pow_add]
    · simp

def probeBit {p : ℕ} (z : ZMod p) : Bool :=
  if p≤2 then false else decide (binaryPow z (p/2)= -1)

theorem probe_bit {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    probeBit z=true ↔ quadraticChar (ZMod p) z= -1 := by
  have pp := (Fact.out : p.Prime)
  have minp := pp.two_le
  have ch : ringChar (ZMod p)=p := ZMod.ringChar_zmod_n p
  by_cases small : p≤2
  · have eq : p=2 := by omega
    have ch₂ : ringChar (ZMod p)=2 := ch.trans eq
    rw [probeBit,if_pos small]
    by_cases h : z=0
    · simp [h,quadraticChar_zero]
    · rw [quadraticChar_eq_one_of_char_two ch₂ h]
      norm_num
  · have ch₂ : ringChar (ZMod p)≠2 := fun e=>small (by rw [←ch,e])
    rw [probeBit,if_neg small,binary_pow,decide_eq_true_eq]
    have h := quadraticChar_eq_pow_of_char_ne_two' ch₂ z
    rw [ZMod.card] at h
    rw [←h]
    constructor
    · intro val
      rcases quadraticChar_dichotomy (F:=ZMod p) (a:=z) (by
        intro e
        rw [e,quadraticChar_zero,Int.cast_zero] at val
        exact one_ne_zero (neg_eq_zero.mp val.symm)) with pos|neg
      · have e : (1:ZMod p)= -1 := by simpa [pos] using val
        have k : (2:ZMod p)=0 := by calc
          (2:ZMod p) = 1+1 := by norm_num
          _ = 1+(-1) := congrArg (1+·) e
          _ = 0 := by simp
        have primeDvd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast k)
        exact (small (Nat.le_of_dvd (by decide) primeDvd)).elim
      · exact neg
    · intro eq
      rw [eq,Int.cast_neg,Int.cast_one]

def rowColumn (ws : PrivateWordProduct.Records) (c : Word→ZMod 2) : ZMod 2 :=
  (ws.map (fun w=>(w.1.2:ZMod 2)*c w.2)).sum

def atomEntries (bad : ℤ) (a : Atom) : SmallPart.Factors→List (SelectedFieldColumns.Label×ZMod 2)
  | [] => []
  | (p,e)::xs =>
    if (p:ℤ)∣bad then atomEntries bad a xs
    else (⟨p,(a.point.1:ZMod p)*(a.point.2:ZMod p)⁻¹⟩,(e:ZMod 2))::atomEntries bad a xs

def idealEntries (bad : ℤ) (w : Word) : List (SelectedFieldColumns.Label×ZMod 2) :=
  (w.map (fun a=>atomEntries bad a a.algebraic)).flatten

def rowIdeal (bad : ℤ) (ws : PrivateWordProduct.Records) :
    List (SelectedFieldColumns.Label×ZMod 2) :=
  (ws.map (fun w=>(idealEntries bad w.2).map (fun z=>(z.1,(w.1.2:ZMod 2)*z.2)))).flatten

def evaluation {d : ℕ} (f : FieldIncidences.Form d) (a b : ℕ) : ℤ :=
  (List.ofFn fun i : Fin (d+1)=>f i*(a:ℤ)^i.val*(b:ℤ)^(d-i.val)).sum

theorem eval_eq {d : ℕ} (f : FieldIncidences.Form d) (a b : ℕ) :
    evaluation f a b=FieldIncidences.evaluation f (a,b) := by
  simp only [evaluation,List.sum_ofFn,FieldIncidences.evaluation,ProjectiveRoots.homogeneous]

def signCount {N k : ℕ} (F : Family N k) (j : FieldSlot k) (ws : PrivateWordProduct.Records) : ℕ :=
  (ws.map fun w=>w.1.2*(w.2.filter fun a=>evaluation (F.proposal j).form a.point.1 a.point.2<0).length).sum

def normEntries (ws : PrivateWordProduct.Records) : List (ℕ×ℕ) :=
  (ws.map fun w=>(w.2.map (fun a=>a.algebraic.map (fun pe=>(pe.1,w.1.2*pe.2)))).flatten).flatten

def occurrenceCount (ws : PrivateWordProduct.Records) : ℕ :=
  (ws.map (fun w=>w.1.2*w.2.length)).sum

variable {N k : ℕ} (F : Family N k)

def probeEntries (j : FieldSlot k) (ws : PrivateWordProduct.Records) :
    List (MatrixKey F×ZMod 2) :=
  List.ofFn (fun i : F.Probe j=>
    let p := F.probes j i
    (.certificate (.probe j i),rowColumn ws (fun w=>(w.map (fun a=>
      if probeBit ((a.point.1:ZMod p.p)-(a.point.2:ZMod p.p)*p.r) then (1:ZMod 2) else 0)).sum)))

def emit (j : FieldSlot k) (ws : PrivateWordProduct.Records) (privateRow : Bool) :
    List (MatrixKey F×ZMod 2) :=
  (NativePhysicalExponents.entries (slotID j) ws).map (fun e=>((.certificate (.rational e.1),e.2):MatrixKey F×ZMod 2)) ++
  (rowIdeal (F.bad j) ws).map (fun a=>((.certificate (.ideal j a.1),a.2):MatrixKey F×ZMod 2)) ++
  probeEntries F j ws ++ (normEntries ws).map (fun z=>((.normPrime z.1,z.2):MatrixKey F×ZMod 2)) ++
  ([((.occurrence j : MatrixKey F),occurrenceCount ws),(.normSign,signCount F j ws),(.privateParity,if privateRow then 1 else 0)] : List (MatrixKey F×ZMod 2))

def flags {raw : ℕ} (A : Archive raw k) : List (List (MatrixKey F)) :=
  A.privateRows.map (fun w=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (emit F none w.2 true)) ++
  A.pivotRows.map (fun w=>SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount)
    (emit F (some w.2.1) [(w.1,w.2.2)] false))

theorem allowed_iff (j : FieldSlot k) (badEq : F.bad j=NativeProbeParameters.bad (F.proposal j))
    (p : ℕ) (prime : p.Prime) :
    RetainedBitPreparation.allowed F j p ↔ ¬(p:ℤ)∣F.bad j := by
  haveI : Fact p.Prime := ⟨prime⟩
  refine ⟨fun h=>h.2.2,fun h=>⟨prime,?_,h⟩⟩
  apply NativeSylvesterGood.good_at _ 1
  rw [badEq] at h
  exact h

theorem atom_entries (j : FieldSlot k) (badEq : F.bad j=NativeProbeParameters.bad (F.proposal j))
    (a : Atom) (fs : SmallPart.Factors) (prime : ∀ pe∈fs,pe.1.Prime) :
    atomEntries (F.bad j) a fs=NativeSparseIdealEntries.atomEntries (RetainedBitPreparation.allowed F j) a fs := by
  induction fs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨p,e⟩ := b
    have test := allowed_iff F j badEq p (prime _ (List.mem_cons_self))
    have rerun := ih (fun pe hp=>prime pe (List.mem_cons_of_mem _ hp))
    by_cases h : (p:ℤ)∣F.bad j
    · simp only [atomEntries,NativeSparseIdealEntries.atomEntries,if_pos h,if_neg (fun h₀=>test.mp h₀ h),rerun]
    · simp only [atomEntries,NativeSparseIdealEntries.atomEntries,if_neg h,if_pos (test.mpr h),rerun,pointSlope]

theorem row_ideal (j : FieldSlot k) (badEq : F.bad j=NativeProbeParameters.bad (F.proposal j))
    (ws : PrivateWordProduct.Records)
    (prime : ∀ w∈ws,∀ a∈w.2,∀ pe∈a.algebraic,pe.1.Prime) :
    rowIdeal (F.bad j) ws=NativeSparseIdealEntries.rowEntries (RetainedBitPreparation.allowed F j) ws := by
  unfold rowIdeal NativeSparseIdealEntries.rowEntries
  apply congrArg List.flatten
  apply List.map_congr_left
  intro w hw
  apply congrArg (List.map _)
  unfold idealEntries NativeSparseIdealEntries.wordEntries
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  exact atom_entries F j badEq a a.algebraic (prime w hw a ha)

theorem probe_entries (j : FieldSlot k) (ws : PrivateWordProduct.Records) :
    probeEntries F j ws=RetainedBitPreparation.probe F j ws := by
  unfold probeEntries RetainedBitPreparation.probe
  apply congrArg List.ofFn
  funext i
  dsimp only
  apply congrArg (fun c : ZMod 2 => ((.certificate (.probe j i) : MatrixKey F),c))
  have same (c : Word→ZMod 2) : rowColumn ws c=PrivatePhysicalColumns.rowColumn ws c := rfl
  rw [←same]
  apply congrArg (rowColumn ws)
  funext w
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let p := F.probes j i
  letI : Fact p.p.Prime := ⟨p.prime⟩
  let x : ZMod p.p := (a.point.1:ZMod p.p)-(a.point.2:ZMod p.p)*p.r
  have test : probeBit x=true ↔ p.symbol x= -1 := probe_bit x
  unfold NativeRowColumns.probeWeight
  change (if probeBit x then (1:ZMod 2) else 0) =
    (↑(if p.symbol x = -1 then 1 else 0 : ℕ) : ZMod 2)
  by_cases hx : p.symbol x = -1
  · rw [if_pos (test.mpr hx),if_pos hx,Nat.cast_one]
  · rw [if_neg (mt test.mp hx),if_neg hx,Nat.cast_zero]

variable [NeZero N]

theorem emit_eq (j : FieldSlot k) (badEq : F.bad j=NativeProbeParameters.bad (F.proposal j))
    (ws : PrivateWordProduct.Records) (privateRow : Bool)
    (prime : ∀ w∈ws,∀ a∈w.2,∀ pe∈a.algebraic,pe.1.Prime) :
    emit F j ws privateRow=RetainedBitRationalPreparation.emit F j ws privateRow := by
  unfold emit RetainedBitRationalPreparation.emit RetainedBitPreparation.ideal
  rw [probe_entries,row_ideal F j badEq ws prime]
  simp only [signCount,eval_eq]
  rfl

theorem flags_eq {raw : ℕ} (A : Archive raw k)
    (badEq : ∀j,F.bad j=NativeProbeParameters.bad (F.proposal j))
    (value : Fin raw→ZMod N)
    (reached : ∀ r, NativeMixedPrepared.Archive.RowData A F r (A.target value r)) :
    flags F A=RetainedBitRationalPreparation.expandedFlags F A := by
  have primes (r : A.Row) :
      ∀ w∈A.record r,∀ a∈w.2,∀ pe∈a.algebraic,pe.1.Prime := by
    intro w hw a ha pe hp
    obtain ⟨Y,hy⟩ := ((reached r).normAtoms w hw a ha).2.2
    exact (hy.2.1 pe hp).1
  unfold flags RetainedBitRationalPreparation.expandedFlags
  apply congrArg₂ (·++·)
  · apply List.map_congr_left
    intro w hw
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hw
    subst w
    exact congrArg (SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount))
      (emit_eq F none (badEq none) (A.record (.inl i)) true (primes (.inl i)))
  · apply List.map_congr_left
    intro w hw
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hw
    subst w
    let j := A.origin (.inr i)
    exact congrArg (SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount))
      (emit_eq F j (badEq j) (A.record (.inr i)) false (primes (.inr i)))

end LiteralPublicFlags
set_option linter.hashCommand false in
#print axioms LiteralPublicFlags.emit_eq
