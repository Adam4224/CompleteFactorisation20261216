module

public import BitXCursorPreliminary
public import BitXStop

@[expose] public section

/-! Lift exact prefix inspection to runs of an elementary interpreter.
An inspection is implemented by a deterministic segment of the program.
The path includes every instruction in each segment, as well as each draw. -/
namespace BitXCursor

open BitEpochCostCutoff (Instruction)
open BitXStop (Path coins)
open FairStoppedSuffix (Reader)

variable {σ α : Type}

/-- A finite sequence of deterministic elementary transitions. -/
inductive WorkPrefix (step : σ → Instruction σ α) : σ → ℕ → σ → Prop where
  | empty (s : σ) : WorkPrefix step s 0 s
  | work {s t u : σ} {n : ℕ} (head : step s = .work 0 t) (tail : WorkPrefix step t n u) :
      WorkPrefix step s (n+1) u

theorem WorkPrefix.prepend {step : σ → Instruction σ α} {s q : σ} {n : ℕ}
    (work : WorkPrefix step s n q) {tr : List (Option Bool)} {a : Option α}
    (tail : Path step q tr a) :
    Path step s (List.replicate n none ++ tr) a := by
  induction work with
  | empty => exact tail
  | work head _ ih => exact .work head (ih tail)

private theorem work_coins (n : ℕ) (tr : List (Option Bool)) :
    coins (List.replicate n none ++ tr) = coins tr := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

/-- At an entered state, run deterministic work until the next halt or draw.
The two states after a draw are entered with the corresponding extended prefixes. -/
def Inspects (step : σ → Instruction σ α) (entered : List Bool → σ → Prop)
    (inspect : List Bool → Option (Option α)) : Prop :=
  ∀ p s, entered p s → ∃ n q, WorkPrefix step s n q ∧
    match inspect p with
    | some a => step q = .halt a
    | none => ∃ l r, step q = .fair 0 l r ∧ entered (p ++ [false]) l ∧ entered (p ++ [true]) r

theorem path_of_prefix {step : σ → Instruction σ α} {entered : List Bool → σ → Prop}
    {inspect : List Bool → Option (Option α)} (realizes : Inspects step entered inspect)
    {p used : List Bool} {s : σ} {a : Option α} (start : entered p s)
    (stop : inspect (p ++ used) = some a)
    (live : ∀ j, j < used.length → inspect (p ++ used.take j) = none) :
    ∃ tr, Path step s tr a ∧ coins tr = used := by
  induction used generalizing p s with
  | nil =>
    obtain ⟨n,q,work,last⟩ := realizes p s start
    rw [List.append_nil] at stop
    rw [stop] at last
    exact ⟨_,work.prepend (.halt last),work_coins n []⟩
  | cons b u ih =>
    obtain ⟨n,q,work,last⟩ := realizes p s start
    have again : inspect p = none := by simpa only [List.take_zero,List.append_nil] using live 0 (by simp)
    rw [again] at last
    obtain ⟨l,r,draw,left,right⟩ := last
    have next : entered (p ++ [b]) (if b then r else l) := by cases b <;> assumption
    have done : inspect ((p ++ [b]) ++ u) = some a := by
      simpa only [List.append_assoc,List.singleton_append] using stop
    have remaining (j : ℕ) (hj : j < u.length) :
        inspect ((p ++ [b]) ++ u.take j) = none := by
      have earlier := live (j+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hj)
      simpa only [List.append_assoc,List.singleton_append,List.take_succ_cons] using earlier
    obtain ⟨tr,path,reached⟩ := ih next done remaining
    refine ⟨List.replicate n none ++ some b :: tr,work.prepend (.fair b draw path),?_⟩
    rw [work_coins]
    exact congrArg (List.cons b) reached

/-- If the finite reader uses its entire input, it did not already return
on a strict prefix. -/
theorem read_take_before_stop {β : Type*} (r : Reader β) {u : List Bool} {a : β}
    (seen : r.read u = some (a,[])) {j : ℕ} (short : j < u.length) :
    r.read (u.take j) = none := by
  cases before : r.read (u.take j) with
  | none => rfl
  | some hit =>
    obtain ⟨b,preTail⟩ := hit
    have ext := BoundedNativeWord.read_append r (u.take j) preTail b before (u.drop j)
    rw [List.take_append_drop] at ext
    have same := congrArg Prod.snd (Option.some.inj (ext.symm.trans seen))
    have count := congrArg List.length same
    simp only [List.length_append,List.length_nil,List.length_drop] at count
    omega

theorem reader_path {step : σ → Instruction σ α} {entered : List Bool → σ → Prop}
    {inspect : List Bool → Option (Option α)} (realizes : Inspects step entered inspect)
    {β : Type*} (r : Reader β) (result : β → Option α)
    (exactInspect : ∀ u, inspect u = (r.read u).map (fun e => result e.1))
    {s : σ} (start : entered [] s) {w tail : List Bool} {a : β}
    (seen : r.read w = some (a,tail)) :
    ∃ tr, Path step s tr (result a) ∧ w = coins tr ++ tail ∧ (coins tr).length ≤ r.depth := by
  obtain ⟨used,split,count,stop⟩ := read_prefix r seen
  obtain ⟨tr,path,reached⟩ := path_of_prefix realizes start
    (used := used) (by rw [List.nil_append,exactInspect,stop]; rfl)
    (fun j hj => by rw [List.nil_append,exactInspect, read_take_before_stop r stop hj]; rfl)
  exact ⟨tr,path,by rw [reached]; exact split,by rw [reached]; exact count⟩

/-- Use the same long word for the charged program and its agreeing cursor. -/
theorem agreeing_path {step : σ → Instruction σ α} {entered : List Bool → σ → Prop}
    {inspect : List Bool → Option (Option α)} (realizes : Inspects step entered inspect)
    {β : Type*} {r : Reader β} {p : Input β} (same : Agrees r p) (result : β → Option α)
    (exactInspect : ∀ u, inspect u = (r.read u).map (fun e => result e.1))
    {s : σ} (start : entered [] s) :
    ∃ B : ℕ, ∀ w : List Bool, B ≤ w.length →
      ∃ a tail tr, p w = some (a,tail) ∧ Path step s tr (result a) ∧
        w = coins tr ++ tail ∧ (coins tr).length ≤ B := by
  obtain ⟨A,agree⟩ := same
  refine ⟨max A r.depth,fun w room => ?_⟩
  obtain ⟨a,tail,seen⟩ := SmallFactorStreamedGuarantee.reads r w ((le_max_right _ _).trans room)
  obtain ⟨tr,path,split,count⟩ := reader_path realizes r result exactInspect start seen
  exact ⟨a,tail,tr,(agree w ((le_max_left _ _).trans room)).symm.trans seen,
    path,split,count.trans (le_max_right _ _)⟩

/-- A preliminary divisor has its own complete path. The inspector only has
to continue an incomplete preliminary and recognize a completed divisor. -/
theorem preliminary_path {step : σ → Instruction σ α} {entered : List Bool → σ → Prop}
    {inspect : List Bool → Option (Option α)} (realizes : Inspects step entered inspect)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (pos : 0 < N)
    (answer : SmallFactorBranch.Divisor N → α) {s : σ} (start : entered [] s)
    (awaiting : ∀ p, BitDirectJoinedPaidAttempt.pre rh grh N pos p = none → inspect p = none)
    (finish : ∀ p d, BitDirectJoinedPaidAttempt.pre rh grh N pos p = some (some d,[]) →
      inspect p = some (some (answer d)))
    {w tail : List Bool} {d : SmallFactorBranch.Divisor N}
    (seen : BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (some d,tail)) :
    ∃ tr, Path step s tr (some (answer d)) ∧ w = coins tr ++ tail ∧
      (coins tr).length ≤ PrintedSmallFactorPreliminary.wordBits N := by
  let r := PrintedSmallFactorCursor.reader rh grh N pos
  have equal : r.read = BitDirectJoinedPaidAttempt.pre rh grh N pos := pre_reader_eq rh grh N pos
  obtain ⟨used,split,count,stop⟩ := read_prefix r ((congrFun equal w).trans seen)
  obtain ⟨tr,path,reached⟩ := path_of_prefix realizes start
    (used := used) (by simpa only [List.nil_append] using finish used d ((congrFun equal used).symm.trans stop))
    (fun j hj => by
      simpa only [List.nil_append] using
        awaiting (used.take j) ((congrFun equal _).symm.trans (read_take_before_stop r stop hj)))
  refine ⟨tr,path,by rw [reached]; exact split,?_⟩
  rw [reached]
  exact count.trans (PrintedSmallFactorCursor.depth rh grh N pos)

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.agreeing_path

set_option linter.hashCommand false in
#print axioms BitXCursor.preliminary_path
